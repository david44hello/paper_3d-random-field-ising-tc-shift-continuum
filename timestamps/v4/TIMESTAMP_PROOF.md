# Cryptographic Timestamp Proof — paper_3d-random-field-ising-tc-shift-continuum (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-random-field-ising-tc-shift-continuum (v4)`
- **Proof Package Generated:** `2026-12-28 00:40:50 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dcee39fcecdb0d867986d490f6fd9cd5a4fd5614462cf1bfb9026a007ffbe2e2`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 00:40:44 UTC** (signed by DigiCert, serial `0x6D9517253CBB656AB64E91823449788C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 00:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_random_field_ising_tc_shift_continuum_v4.pdf` | 837,789 | `e680b53154d5e52b285560a2e903fa5bc22460bc1c94719ebf7486c0b819355a` |
| `3d_random_field_ising_tc_shift_continuum_v4.tex` | 130,191 | `5382ed6309b05f3196b4a1fb35bbfb590c7866fce12b3f847dd5e58983d1dfc8` |
| `3d_random_field_ising_tc_shift_continuum_v4_source.zip` | 202,616 | `e995926641f0fc45d4bf666e6de4cbce0581fcb64a77c16f226d08be55840001` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dcee39fcecdb0d867986d490f6fd9cd5a4fd5614462cf1bfb9026a007ffbe2e2`) at **`2026-12-28 00:40:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_random_field_ising_tc_shift_continuum_v4.pdf.tsr` certifies `3d_random_field_ising_tc_shift_continuum_v4.pdf` (SHA-256 `e680b53154d5e52b285560a2e903fa5bc22460bc1c94719ebf7486c0b819355a`) at **`2026-12-28 00:40:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dcee39fcecdb0d867986d490f6fd9cd5a4fd5614462cf1bfb9026a007ffbe2e2`) — **Pending Bitcoin confirmation — submitted 2026-12-28 00:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_random_field_ising_tc_shift_continuum_v4.pdf.ots` certifies `3d_random_field_ising_tc_shift_continuum_v4.pdf` (SHA-256 `e680b53154d5e52b285560a2e903fa5bc22460bc1c94719ebf7486c0b819355a`) — **Pending Bitcoin confirmation — submitted 2026-12-28 00:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25701083
- **GitHub:** https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25701083`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-random-field-ising-tc-shift-continuum (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_random_field_ising_tc_shift_continuum_v4.pdf` and `3d_random_field_ising_tc_shift_continuum_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
