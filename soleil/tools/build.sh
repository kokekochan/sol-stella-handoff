#!/bin/sh
# Build the pinned parser, the reference interpreter and the prototype reader.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .build
cd .build
sha=1c4b4068d67061f2a2231ad2b5422e77acea1487ea9890f6320af614f4373dce
version=lua-5.5.1
if [ ! -f "$version.tar.gz" ]; then
    curl -fsSL --retry 3 "https://www.lua.org/ftp/$version.tar.gz" -o "$version.tar.gz.part"
    mv "$version.tar.gz.part" "$version.tar.gz"
fi
printf '%s  %s\n' "$sha" "$version.tar.gz" | sha256sum --check
if [ ! -f "$version/src/lua.h" ]; then
    tar -xzf "$version.tar.gz"
fi
make -s -C "$version" -j4 linux
cc -std=c11 -O2 -Wall -Wextra -Werror -I"$version/src" ../tools/read_proto.c \
   "$version/src/liblua.a" -lm -ldl -o read_proto
"$version/src/lua" -v
cc -std=c11 -O2 -Wall -Wextra -Werror -I"$version/src" ../tools/reference.c \
   "$version/src/liblua.a" -lm -ldl -o reference
