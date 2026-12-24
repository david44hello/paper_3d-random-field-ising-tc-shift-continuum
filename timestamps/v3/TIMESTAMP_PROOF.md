# Cryptographic Timestamp Proof — paper_3d-random-field-ising-tc-shift-continuum (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-random-field-ising-tc-shift-continuum (v3)`
- **Proof Package Generated:** `2026-12-24 02:04:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5d7cd3426cc5addb8994c374fd888fd00abec50464f9fba5a815c5ee75603c55`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 02:04:17 UTC** (signed by DigiCert, serial `0xE638A5F77DAE300EB389F9C643EB52DB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 02:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_random_field_ising_tc_shift_continuum_v3.pdf` | 647,645 | `cc254c15a58a2c1553c3e1f2b45d9017c651c328e3d13084db06fd0c8525ecf8` |
| `3d_random_field_ising_tc_shift_continuum_v3.tex` | 107,026 | `c61f55a928341f023fbda15a3d837291519e777c92d0e7a430573a72ab8640ba` |
| `3d_random_field_ising_tc_shift_continuum_v3_source.zip` | 35,416 | `81ef31cb00dcaebf374c59da328858fb6fef1fd24f222bb4531f59589c945067` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5d7cd3426cc5addb8994c374fd888fd00abec50464f9fba5a815c5ee75603c55`) at **`2026-12-24 02:04:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_random_field_ising_tc_shift_continuum_v3.pdf.tsr` certifies `3d_random_field_ising_tc_shift_continuum_v3.pdf` (SHA-256 `cc254c15a58a2c1553c3e1f2b45d9017c651c328e3d13084db06fd0c8525ecf8`) at **`2026-12-24 02:04:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5d7cd3426cc5addb8994c374fd888fd00abec50464f9fba5a815c5ee75603c55`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_random_field_ising_tc_shift_continuum_v3.pdf.ots` certifies `3d_random_field_ising_tc_shift_continuum_v3.pdf` (SHA-256 `cc254c15a58a2c1553c3e1f2b45d9017c651c328e3d13084db06fd0c8525ecf8`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25565878
- **GitHub:** https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25565878`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-random-field-ising-tc-shift-continuum (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_random_field_ising_tc_shift_continuum_v3.pdf` and `3d_random_field_ising_tc_shift_continuum_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
