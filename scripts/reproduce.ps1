[CmdletBinding()]
param(
    [string] $PdfLaTeX = 'C:\texlive\2025\bin\windows\pdflatex.exe'
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$project = Split-Path -Parent $PSScriptRoot
$stage = [System.IO.Directory]::CreateTempSubdirectory('digit-sum-replay-')
$completed = $false
Push-Location -LiteralPath $project
try {
    uv run python scripts/search_hls_seeds.py --output "$stage/seeds.json" --probe-three
    uv run python scripts/count_solutions.py --max-k 500 --output "$stage/counts.json" > $null
    foreach ($pair in @(
        @{ Generated = 'seeds.json'; Saved = 'outputs/hls_q3_seeds.json' }
        @{ Generated = 'counts.json'; Saved = 'outputs/counts_1_500.json' }
    )) {
        $actual = [IO.File]::ReadAllText((Join-Path $stage.FullName $pair.Generated)).Replace("`r`n", "`n")
        $saved = [IO.File]::ReadAllText((Join-Path $project $pair.Saved)).Replace("`r`n", "`n")
        if ($actual -cne $saved) { throw "Certificate mismatch in $($pair.Saved)" }
    }
    uv run python scripts/verify_blocks.py
    uv run python scripts/audit_formalization.py
    Push-Location -LiteralPath (Join-Path $project 'paper')
    try {
        foreach ($pass in 1..2) {
            & $PdfLaTeX -interaction=nonstopmode -halt-on-error "-output-directory=$($stage.FullName)" main.tex > $null
        }
        $log = Get-Content -Raw -LiteralPath (Join-Path $stage.FullName 'main.log')
        if ($log -match '(?im)(LaTeX Warning:|Package [^\r\n]+ Warning:|Overfull|Underfull|undefined references)') {
            throw "Inspect the TeX log at $($stage.FullName)/main.log"
        }
        if ($log -notmatch 'Output written on [\s\S]*?\(([6-8]) pages,') {
            throw 'Unexpected paper page count'
        }
        $rendered = Join-Path $stage.FullName 'main.pdf'
        Copy-Item -LiteralPath $rendered -Destination (Join-Path $project 'paper/main.pdf')
        Copy-Item -LiteralPath $rendered -Destination (Join-Path $project 'paper.pdf')
        Write-Output "Paper compiled in two passes ($($Matches[1]) pages)."
    } finally {
        Pop-Location
    }
    $completed = $true
    Write-Output "Certificates, finite tables, proof audit, upstream drafts and paper verified."
} finally {
    Pop-Location
    if ($completed) {
        foreach ($file in Get-ChildItem -LiteralPath $stage.FullName -File) {
            Remove-Item -LiteralPath $file.FullName
        }
        Remove-Item -LiteralPath $stage.FullName
    }
}
