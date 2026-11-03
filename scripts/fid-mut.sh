#!/bin/bash
# T3 fidélité : contre-épreuve. La référence de wrongEpoch avec la mise à jour de sbFlags faussée (bit mis à 1 au
# lieu de 0) doit être réfutée par le miter.
FID=${FID:-$HOME/fid-dev}; ROOT=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$FID/mut"; sed "s/wire t31 = 1.b0;/wire t31 = 1'b1;/" "$FID/ref/fid_wrongEpoch.v" > "$FID/mut/fid_wrongEpoch.v"
grep -c "t31 = 1'b1" "$FID/mut/fid_wrongEpoch.v"
cp "$FID/ref/fid_wrongEpoch.v" "$FID/ref/fid_wrongEpoch.v.ok"; cp "$FID/mut/fid_wrongEpoch.v" "$FID/ref/fid_wrongEpoch.v"
bash "$ROOT/scripts/fid-miter.sh" wrongEpoch
mv "$FID/ref/fid_wrongEpoch.v.ok" "$FID/ref/fid_wrongEpoch.v"
