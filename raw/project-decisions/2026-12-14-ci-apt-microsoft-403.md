# CI: apt-get update fails on a 403 from packages.microsoft.com (2026-12-14)

- CI run `49198772255` (`e9ee862`), attempt 1: job "Twin module (FamFixedUncCanceledB (+4))" failed in the step "Allow bwrap user namespaces".
- CI run `49255562424` (`039be08`), attempts 1 and 2: job "Heavy module (R15)" failed in the same step both times.
- Log (attempt 2): `E: Failed to fetch https://packages.microsoft.com/ubuntu/26.04/prod/dists/resolute/InRelease 403 Forbidden`, `E: The repository ... is no longer signed.`, exit code 100. The failing command is `sudo apt-get update -qq`. No Lean step ran.
- Cause: a third-party apt source of the GitHub runner image (Microsoft packages) sometimes returns 403. `apt-get update` then exits 100, but the Ubuntu indexes are updated.
- Fix (all 8 setup steps in `ci.yml`, `paranoid.yml`, `paranoid-heavy.yml`): `sudo apt-get update -qq || echo "::warning::..."`. The next line `sudo apt-get install -y -qq bubblewrap` and `scripts/setup-bwrap-apparmor.sh` must still succeed, so no check is removed or relaxed. This is a setup step, not a gate.
