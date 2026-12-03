"""Append a library whose roots are every top-level .lean file, so `lake build +Mod` works for any stage."""
import pathlib
mods = sorted(p.stem for p in pathlib.Path(".").glob("*.lean"))
with open("lakefile.toml", "a") as f:
    f.write('\n[[lean_lib]]\nname = "Stages"\nroots = [' + ", ".join(f'"{m}"' for m in mods) + "]\n")
print(f"{len(mods)} modules registered")
