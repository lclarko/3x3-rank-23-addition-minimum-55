import Equivalence
/- Literal table and theorem statement bodies from Rudich and Rousseau,
   lb22_zenodo, FullTable_02_Wang and FullTable_03_Theorems. Apache 2.0.
   These are TYPES, not local proofs of the published bounds. In this
   transcription the bit field is Boolean, and table is replaced using
   FullTable_02_Theorems.table_is_the_campaign_table. No source axioms. -/
namespace Cited
local notation "ℕ" => Nat
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def wang_table : List (List Nat) := [
  -- row 9
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100],  -- 0
  -- row 8
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80],  -- 1
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x40, 0xa0, 0x100],  -- 2
  [0x1, 0x2, 0x8, 0x14, 0x20, 0x44, 0x80, 0x100],  -- 3
  -- row 7
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40],  -- 4
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x40, 0xa0],  -- 5
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x40, 0x100],  -- 6
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x60, 0x100],  -- 7
  [0x1, 0x2, 0x4, 0x8, 0x40, 0xa0, 0x130],  -- 8
  [0x1, 0x2, 0x4, 0x8, 0x50, 0xa0, 0x100],  -- 9
  [0x1, 0x2, 0x8, 0x10, 0x44, 0xa0, 0x100],  -- 10
  [0x1, 0x2, 0x8, 0x14, 0x20, 0x44, 0x80],  -- 11
  [0x1, 0x2, 0x8, 0x14, 0x20, 0x80, 0x100],  -- 12
  [0x1, 0x2, 0x8, 0x14, 0x44, 0xa0, 0x100],  -- 13
  [0x1, 0x2, 0x8, 0x14, 0x60, 0x80, 0x100],  -- 14
  [0x1, 0x2, 0x8, 0x20, 0x54, 0x80, 0x100],  -- 15
  [0x1, 0x2, 0xc, 0x20, 0x50, 0x94, 0x100],  -- 16
  [0x1, 0xa, 0x14, 0x20, 0x44, 0x80, 0x106],  -- 17
  -- row 6
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x20],  -- 18
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x40],  -- 19
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x60],  -- 20
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x100],  -- 21
  [0x1, 0x2, 0x4, 0x8, 0x40, 0xa0],  -- 22
  [0x1, 0x2, 0x4, 0x8, 0x50, 0x80],  -- 23
  [0x1, 0x2, 0x4, 0x8, 0x50, 0xa0],  -- 24
  [0x1, 0x2, 0x4, 0x8, 0x50, 0x100],  -- 25
  [0x1, 0x2, 0x4, 0x8, 0x80, 0x120],  -- 26
  [0x1, 0x2, 0x4, 0x8, 0xa0, 0x130],  -- 27
  [0x1, 0x2, 0x4, 0x50, 0xa0, 0x118],  -- 28
  [0x1, 0x2, 0x8, 0x10, 0x44, 0xa0],  -- 29
  [0x1, 0x2, 0x8, 0x10, 0x44, 0x100],  -- 30
  [0x1, 0x2, 0x8, 0x14, 0x20, 0x44],  -- 31
  [0x1, 0x2, 0x8, 0x14, 0x20, 0x80],  -- 32
  [0x1, 0x2, 0x8, 0x14, 0x44, 0xa0],  -- 33
  [0x1, 0x2, 0x8, 0x14, 0x44, 0x100],  -- 34
  [0x1, 0x2, 0x8, 0x14, 0x60, 0x80],  -- 35
  [0x1, 0x2, 0x8, 0x14, 0x60, 0x100],  -- 36
  [0x1, 0x2, 0x8, 0x14, 0x80, 0x100],  -- 37
  [0x1, 0x2, 0x8, 0x14, 0x80, 0x120],  -- 38
  [0x1, 0x2, 0x8, 0x14, 0xa0, 0x100],  -- 39
  [0x1, 0x2, 0x8, 0x20, 0x54, 0x80],  -- 40
  [0x1, 0x2, 0x8, 0x20, 0x54, 0x180],  -- 41
  [0x1, 0x2, 0x8, 0x20, 0x80, 0x100],  -- 42
  [0x1, 0x2, 0x8, 0x20, 0x80, 0x110],  -- 43
  [0x1, 0x2, 0x8, 0x20, 0x84, 0x110],  -- 44
  [0x1, 0x2, 0x8, 0x44, 0xa0, 0x100],  -- 45
  [0x1, 0x2, 0x8, 0x44, 0xa0, 0x120],  -- 46
  [0x1, 0x2, 0x8, 0x44, 0xa0, 0x130],  -- 47
  [0x1, 0x2, 0x8, 0x54, 0xa0, 0x100],  -- 48
  [0x1, 0x2, 0x8, 0x60, 0x84, 0x100],  -- 49
  [0x1, 0x2, 0x8, 0x60, 0x84, 0x110],  -- 50
  [0x1, 0x2, 0xc, 0x20, 0x50, 0x94],  -- 51
  [0x1, 0x2, 0xc, 0x20, 0x50, 0x100],  -- 52
  [0x1, 0x2, 0xc, 0x20, 0x50, 0x180],  -- 53
  [0x1, 0x2, 0xc, 0x20, 0x84, 0x100],  -- 54
  [0x1, 0x2, 0xc, 0x20, 0x84, 0x110],  -- 55
  [0x1, 0x2, 0xc, 0x50, 0xa0, 0x100],  -- 56
  [0x1, 0x2, 0xc, 0x60, 0x84, 0x110],  -- 57
  [0x1, 0x2, 0x20, 0x50, 0x98, 0x100],  -- 58
  [0x1, 0x2, 0x20, 0x50, 0x98, 0x108],  -- 59
  [0x1, 0x2, 0x20, 0x50, 0x9c, 0x100],  -- 60
  [0x1, 0x2, 0x20, 0x50, 0x9c, 0x108],  -- 61
  [0x1, 0x2, 0x20, 0x50, 0x9c, 0x110],  -- 62
  [0x1, 0xa, 0x10, 0x44, 0xa0, 0x100],  -- 63
  [0x1, 0xa, 0x10, 0x44, 0xa0, 0x102],  -- 64
  [0x1, 0xa, 0x10, 0x44, 0xa0, 0x104],  -- 65
  [0x1, 0xa, 0x10, 0x44, 0xa4, 0x104],  -- 66
  [0x1, 0xa, 0x10, 0x44, 0xa4, 0x106],  -- 67
  [0x1, 0xa, 0x10, 0x44, 0xa4, 0x120],  -- 68
  [0x1, 0xa, 0x10, 0x60, 0xa4, 0x100],  -- 69
  [0x1, 0xa, 0x10, 0x60, 0xa4, 0x102],  -- 70
  [0x1, 0xa, 0x14, 0x20, 0x44, 0x80],  -- 71
  [0x1, 0xa, 0x14, 0x20, 0x44, 0x102],  -- 72
  [0x1, 0xa, 0x14, 0x20, 0xc0, 0x142],  -- 73
  [0x1, 0xa, 0x14, 0x20, 0xc0, 0x144],  -- 74
  [0x1, 0xa, 0x14, 0x44, 0xa0, 0x106],  -- 75
  [0x1, 0xa, 0x14, 0x44, 0xa0, 0x120],  -- 76
  [0x1, 0xa, 0x14, 0x60, 0x80, 0x104],  -- 77
  [0x1, 0xa, 0x14, 0x60, 0x80, 0x106],  -- 78
  [0x1, 0xa, 0x14, 0x60, 0xa0, 0x102],  -- 79
  [0x1, 0xa, 0x14, 0x60, 0xa0, 0x104],  -- 80
  [0x1, 0xa, 0x14, 0x60, 0xa0, 0x122],  -- 81
  [0x1, 0xa, 0x14, 0x60, 0xa0, 0x124],  -- 82
  [0x1, 0xa, 0x20, 0x44, 0x90, 0x112],  -- 83
  [0x1, 0xa, 0x20, 0x54, 0x80, 0x102],  -- 84
  [0xa, 0x14, 0x23, 0x44, 0x83, 0x106],  -- 85
  -- row 5
  [0x1, 0x2, 0x4, 0x8, 0x10],  -- 86
  [0x1, 0x2, 0x4, 0x8, 0x40],  -- 87
  [0x1, 0x2, 0x4, 0x8, 0x50],  -- 88
  [0x1, 0x2, 0x4, 0x8, 0x80],  -- 89
  [0x1, 0x2, 0x4, 0x8, 0xa0],  -- 90
  [0x1, 0x2, 0x4, 0x50, 0x98],  -- 91
  [0x1, 0x2, 0x4, 0x50, 0xa0],  -- 92
  [0x1, 0x2, 0x8, 0x10, 0x44],  -- 93
  [0x1, 0x2, 0x8, 0x10, 0x100],  -- 94
  [0x1, 0x2, 0x8, 0x14, 0x20],  -- 95
  [0x1, 0x2, 0x8, 0x14, 0x44],  -- 96
  [0x1, 0x2, 0x8, 0x14, 0x60],  -- 97
  [0x1, 0x2, 0x8, 0x14, 0x80],  -- 98
  [0x1, 0x2, 0x8, 0x14, 0xa0],  -- 99
  [0x1, 0x2, 0x8, 0x14, 0x100],  -- 100
  [0x1, 0x2, 0x8, 0x20, 0x54],  -- 101
  [0x1, 0x2, 0x8, 0x20, 0x80],  -- 102
  [0x1, 0x2, 0x8, 0x20, 0x84],  -- 103
  [0x1, 0x2, 0x8, 0x20, 0x180],  -- 104
  [0x1, 0x2, 0x8, 0x44, 0xa0],  -- 105
  [0x1, 0x2, 0x8, 0x44, 0x100],  -- 106
  [0x1, 0x2, 0x8, 0x44, 0x110],  -- 107
  [0x1, 0x2, 0x8, 0x54, 0xa0],  -- 108
  [0x1, 0x2, 0x8, 0x54, 0x100],  -- 109
  [0x1, 0x2, 0x8, 0x60, 0x84],  -- 110
  [0x1, 0x2, 0x8, 0x60, 0x100],  -- 111
  [0x1, 0x2, 0x8, 0x60, 0x110],  -- 112
  [0x1, 0x2, 0x8, 0x60, 0x180],  -- 113
  [0x1, 0x2, 0x8, 0xa0, 0x100],  -- 114
  [0x1, 0x2, 0x8, 0xa0, 0x120],  -- 115
  [0x1, 0x2, 0x8, 0xa0, 0x130],  -- 116
  [0x1, 0x2, 0xc, 0x20, 0x50],  -- 117
  [0x1, 0x2, 0xc, 0x20, 0x84],  -- 118
  [0x1, 0x2, 0xc, 0x20, 0x100],  -- 119
  [0x1, 0x2, 0xc, 0x20, 0x110],  -- 120
  [0x1, 0x2, 0xc, 0x20, 0x180],  -- 121
  [0x1, 0x2, 0xc, 0x50, 0x94],  -- 122
  [0x1, 0x2, 0xc, 0x50, 0xa0],  -- 123
  [0x1, 0x2, 0xc, 0x50, 0x100],  -- 124
  [0x1, 0x2, 0xc, 0x60, 0x84],  -- 125
  [0x1, 0x2, 0xc, 0x60, 0x100],  -- 126
  [0x1, 0x2, 0xc, 0x60, 0x110],  -- 127
  [0x1, 0x2, 0xc, 0x60, 0x180],  -- 128
  [0x1, 0x2, 0xc, 0x84, 0x120],  -- 129
  [0x1, 0x2, 0xc, 0xa0, 0x100],  -- 130
  [0x1, 0x2, 0xc, 0xa0, 0x120],  -- 131
  [0x1, 0x2, 0xc, 0xa0, 0x130],  -- 132
  [0x1, 0x2, 0x20, 0x50, 0x98],  -- 133
  [0x1, 0x2, 0x20, 0x50, 0x9c],  -- 134
  [0x1, 0x2, 0x20, 0x50, 0x100],  -- 135
  [0x1, 0x2, 0x20, 0x50, 0x108],  -- 136
  [0x1, 0x2, 0x20, 0x50, 0x110],  -- 137
  [0x1, 0x2, 0x20, 0x50, 0x190],  -- 138
  [0x1, 0x2, 0x20, 0x50, 0x198],  -- 139
  [0x1, 0x2, 0x20, 0x54, 0x100],  -- 140
  [0x1, 0x2, 0x20, 0x54, 0x108],  -- 141
  [0x1, 0x2, 0x20, 0x54, 0x110],  -- 142
  [0x1, 0x2, 0x20, 0x54, 0x190],  -- 143
  [0x1, 0x2, 0x20, 0x54, 0x198],  -- 144
  [0x1, 0x2, 0x50, 0xa0, 0x118],  -- 145
  [0x1, 0x2, 0x54, 0xa0, 0x118],  -- 146
  [0x1, 0xa, 0x10, 0x44, 0xa0],  -- 147
  [0x1, 0xa, 0x10, 0x44, 0xa4],  -- 148
  [0x1, 0xa, 0x10, 0x44, 0x100],  -- 149
  [0x1, 0xa, 0x10, 0x44, 0x102],  -- 150
  [0x1, 0xa, 0x10, 0x44, 0x120],  -- 151
  [0x1, 0xa, 0x10, 0x60, 0xa4],  -- 152
  [0x1, 0xa, 0x10, 0x60, 0x100],  -- 153
  [0x1, 0xa, 0x10, 0x60, 0x120],  -- 154
  [0x1, 0xa, 0x10, 0x60, 0x122],  -- 155
  [0x1, 0xa, 0x14, 0x20, 0x44],  -- 156
  [0x1, 0xa, 0x14, 0x20, 0x80],  -- 157
  [0x1, 0xa, 0x14, 0x20, 0xc0],  -- 158
  [0x1, 0xa, 0x14, 0x44, 0xa0],  -- 159
  [0x1, 0xa, 0x14, 0x44, 0x102],  -- 160
  [0x1, 0xa, 0x14, 0x44, 0x120],  -- 161
  [0x1, 0xa, 0x14, 0x60, 0x80],  -- 162
  [0x1, 0xa, 0x14, 0x60, 0xa0],  -- 163
  [0x1, 0xa, 0x14, 0x60, 0x100],  -- 164
  [0x1, 0xa, 0x14, 0x60, 0x120],  -- 165
  [0x1, 0xa, 0x14, 0x60, 0x122],  -- 166
  [0x1, 0xa, 0x14, 0x80, 0x102],  -- 167
  [0x1, 0xa, 0x14, 0x80, 0x104],  -- 168
  [0x1, 0xa, 0x14, 0x80, 0x120],  -- 169
  [0x1, 0xa, 0x14, 0x80, 0x124],  -- 170
  [0x1, 0xa, 0x14, 0x80, 0x126],  -- 171
  [0x1, 0xa, 0x14, 0xa0, 0x100],  -- 172
  [0x1, 0xa, 0x14, 0xa0, 0x102],  -- 173
  [0x1, 0xa, 0x14, 0xa0, 0x104],  -- 174
  [0x1, 0xa, 0x14, 0xa0, 0x106],  -- 175
  [0x1, 0xa, 0x20, 0x44, 0x80],  -- 176
  [0x1, 0xa, 0x20, 0x44, 0x90],  -- 177
  [0x1, 0xa, 0x20, 0x44, 0x110],  -- 178
  [0x1, 0xa, 0x20, 0x54, 0x80],  -- 179
  [0x1, 0xa, 0x20, 0x54, 0x90],  -- 180
  [0x1, 0xa, 0x20, 0x54, 0x102],  -- 181
  [0x1, 0xa, 0x20, 0x54, 0x110],  -- 182
  [0x1, 0xa, 0x20, 0x54, 0x180],  -- 183
  [0x1, 0xa, 0x20, 0x54, 0x182],  -- 184
  [0x1, 0xa, 0x20, 0x54, 0x190],  -- 185
  [0x1, 0xa, 0x20, 0x80, 0x102],  -- 186
  [0x1, 0xa, 0x20, 0x80, 0x106],  -- 187
  [0x1, 0xa, 0x20, 0x80, 0x112],  -- 188
  [0x1, 0xa, 0x20, 0x80, 0x116],  -- 189
  [0x1, 0xa, 0x20, 0x80, 0x144],  -- 190
  [0x1, 0xa, 0x20, 0x80, 0x146],  -- 191
  [0x1, 0xa, 0x20, 0x80, 0x154],  -- 192
  [0x1, 0xa, 0x20, 0x80, 0x156],  -- 193
  [0x1, 0xa, 0x20, 0x84, 0x106],  -- 194
  [0x1, 0xa, 0x20, 0x84, 0x112],  -- 195
  [0x1, 0xa, 0x20, 0x84, 0x116],  -- 196
  [0x1, 0xa, 0x20, 0x84, 0x144],  -- 197
  [0x1, 0xa, 0x20, 0x84, 0x146],  -- 198
  [0x1, 0xa, 0x20, 0x84, 0x150],  -- 199
  [0x1, 0xa, 0x20, 0x84, 0x152],  -- 200
  [0x1, 0xa, 0x20, 0x84, 0x154],  -- 201
  [0x1, 0xa, 0x44, 0xa0, 0x130],  -- 202
  [0x1, 0xa, 0x44, 0xb0, 0x110],  -- 203
  [0x1, 0xa, 0x44, 0xb0, 0x112],  -- 204
  [0x1, 0xa, 0x44, 0xb0, 0x114],  -- 205
  [0x1, 0xa, 0x54, 0xa0, 0x100],  -- 206
  [0x1, 0xa, 0x54, 0xa0, 0x102],  -- 207
  [0x1, 0xa, 0x54, 0xa0, 0x104],  -- 208
  [0x1, 0xa, 0x54, 0xa0, 0x120],  -- 209
  [0x1, 0xa, 0x54, 0xa0, 0x122],  -- 210
  [0x1, 0xa, 0x54, 0xa0, 0x124],  -- 211
  [0x1, 0xa, 0x60, 0x84, 0x112],  -- 212
  [0x1, 0xa, 0x60, 0x84, 0x114],  -- 213
  [0x1, 0xa, 0x60, 0x84, 0x116],  -- 214
  [0x1, 0xa, 0x60, 0x84, 0x124],  -- 215
  [0x1, 0xa, 0x60, 0x84, 0x126],  -- 216
  [0x1, 0xa, 0x60, 0x84, 0x134],  -- 217
  [0x1, 0xa, 0x60, 0x84, 0x136],  -- 218
  [0x1, 0x10, 0x24, 0xc0, 0x144],  -- 219
  [0x1, 0x10, 0x24, 0xc0, 0x14e],  -- 220
  [0x1, 0x10, 0x24, 0xc4, 0x14a],  -- 221
  [0x1, 0x10, 0x60, 0x84, 0x106],  -- 222
  [0x1, 0x10, 0x60, 0x84, 0x126],  -- 223
  [0x1, 0x10, 0x60, 0x84, 0x12e],  -- 224
  [0x1, 0x10, 0x60, 0x8c, 0x106],  -- 225
  [0x1, 0x10, 0x60, 0x8c, 0x122],  -- 226
  [0x1, 0x10, 0x60, 0x8c, 0x126],  -- 227
  [0x1, 0x10, 0x60, 0xa4, 0x106],  -- 228
  [0x1, 0x10, 0x60, 0xa4, 0x10a],  -- 229
  [0x1, 0x10, 0x60, 0xa4, 0x10e],  -- 230
  [0x1, 0x10, 0x62, 0x8c, 0x100],  -- 231
  [0x1, 0x10, 0x62, 0x8c, 0x102],  -- 232
  [0x1, 0x10, 0x62, 0x8c, 0x104],  -- 233
  [0x1, 0x10, 0x62, 0xa4, 0x108],  -- 234
  [0x1, 0x14, 0x26, 0x88, 0x146],  -- 235
  [0x1, 0x14, 0x60, 0x88, 0x106],  -- 236
  [0x1, 0x14, 0x60, 0x88, 0x10a],  -- 237
  [0x1, 0x14, 0x60, 0x88, 0x126],  -- 238
  [0xa, 0x13, 0x44, 0xa0, 0x106],  -- 239
  [0xa, 0x13, 0x44, 0xa1, 0x105],  -- 240
  [0xa, 0x13, 0x44, 0xa2, 0x102],  -- 241
  [0xa, 0x13, 0x44, 0xa4, 0x102],  -- 242
  [0xa, 0x14, 0x23, 0x44, 0x83],  -- 243
  [0xa, 0x14, 0x23, 0x44, 0x85],  -- 244
  [0xa, 0x14, 0x44, 0xa1, 0x106],  -- 245
  [0xa, 0x14, 0x44, 0xa2, 0x103],  -- 246
  [0xa, 0x14, 0x60, 0x87, 0x103],  -- 247
  -- row 4
  [0x1, 0x2, 0x4, 0x8],  -- 248
  [0x1, 0x2, 0x4, 0x50],  -- 249
  [0x1, 0x2, 0x8, 0x10],  -- 250
  [0x1, 0x2, 0x8, 0x14],  -- 251
  [0x1, 0x2, 0x8, 0x20],  -- 252
  [0x1, 0x2, 0x8, 0x44],  -- 253
  [0x1, 0x2, 0x8, 0x54],  -- 254
  [0x1, 0x2, 0x8, 0x60],  -- 255
  [0x1, 0x2, 0x8, 0xa0],  -- 256
  [0x1, 0x2, 0x8, 0x100],  -- 257
  [0x1, 0x2, 0x8, 0x110],  -- 258
  [0x1, 0x2, 0xc, 0x20],  -- 259
  [0x1, 0x2, 0xc, 0x50],  -- 260
  [0x1, 0x2, 0xc, 0x60],  -- 261
  [0x1, 0x2, 0xc, 0x84],  -- 262
  [0x1, 0x2, 0xc, 0xa0],  -- 263
  [0x1, 0x2, 0xc, 0x100],  -- 264
  [0x1, 0x2, 0xc, 0x110],  -- 265
  [0x1, 0x2, 0x20, 0x50],  -- 266
  [0x1, 0x2, 0x20, 0x54],  -- 267
  [0x1, 0x2, 0x20, 0x100],  -- 268
  [0x1, 0x2, 0x20, 0x108],  -- 269
  [0x1, 0x2, 0x20, 0x140],  -- 270
  [0x1, 0x2, 0x20, 0x150],  -- 271
  [0x1, 0x2, 0x50, 0x98],  -- 272
  [0x1, 0x2, 0x50, 0x9c],  -- 273
  [0x1, 0x2, 0x50, 0xa0],  -- 274
  [0x1, 0x2, 0x54, 0xa0],  -- 275
  [0x1, 0x2, 0x60, 0x110],  -- 276
  [0x1, 0x2, 0x60, 0x128],  -- 277
  [0x1, 0x2, 0x60, 0x130],  -- 278
  [0x1, 0xa, 0x10, 0x44],  -- 279
  [0x1, 0xa, 0x10, 0x60],  -- 280
  [0x1, 0xa, 0x10, 0x100],  -- 281
  [0x1, 0xa, 0x10, 0x102],  -- 282
  [0x1, 0xa, 0x14, 0x20],  -- 283
  [0x1, 0xa, 0x14, 0x44],  -- 284
  [0x1, 0xa, 0x14, 0x60],  -- 285
  [0x1, 0xa, 0x14, 0x80],  -- 286
  [0x1, 0xa, 0x14, 0xa0],  -- 287
  [0x1, 0xa, 0x14, 0x100],  -- 288
  [0x1, 0xa, 0x14, 0x102],  -- 289
  [0x1, 0xa, 0x20, 0x44],  -- 290
  [0x1, 0xa, 0x20, 0x54],  -- 291
  [0x1, 0xa, 0x20, 0x80],  -- 292
  [0x1, 0xa, 0x20, 0x84],  -- 293
  [0x1, 0xa, 0x20, 0x102],  -- 294
  [0x1, 0xa, 0x20, 0x110],  -- 295
  [0x1, 0xa, 0x20, 0x140],  -- 296
  [0x1, 0xa, 0x20, 0x150],  -- 297
  [0x1, 0xa, 0x20, 0x180],  -- 298
  [0x1, 0xa, 0x20, 0x182],  -- 299
  [0x1, 0xa, 0x44, 0xa0],  -- 300
  [0x1, 0xa, 0x44, 0xb0],  -- 301
  [0x1, 0xa, 0x44, 0x130],  -- 302
  [0x1, 0xa, 0x54, 0xa0],  -- 303
  [0x1, 0xa, 0x54, 0x100],  -- 304
  [0x1, 0xa, 0x54, 0x102],  -- 305
  [0x1, 0xa, 0x60, 0x84],  -- 306
  [0x1, 0xa, 0x60, 0x110],  -- 307
  [0x1, 0xa, 0x60, 0x120],  -- 308
  [0x1, 0xa, 0x60, 0x122],  -- 309
  [0x1, 0xa, 0x60, 0x130],  -- 310
  [0x1, 0xa, 0x60, 0x180],  -- 311
  [0x1, 0xa, 0x60, 0x182],  -- 312
  [0x1, 0xa, 0xa0, 0x100],  -- 313
  [0x1, 0xa, 0xa0, 0x102],  -- 314
  [0x1, 0xa, 0xa0, 0x104],  -- 315
  [0x1, 0xa, 0xa0, 0x106],  -- 316
  [0x1, 0xa, 0xa0, 0x120],  -- 317
  [0x1, 0xa, 0xa0, 0x122],  -- 318
  [0x1, 0xa, 0xa0, 0x124],  -- 319
  [0x1, 0xa, 0xa0, 0x130],  -- 320
  [0x1, 0xa, 0xa0, 0x132],  -- 321
  [0x1, 0xa, 0xa0, 0x134],  -- 322
  [0x1, 0x10, 0x24, 0xc0],  -- 323
  [0x1, 0x10, 0x24, 0xc4],  -- 324
  [0x1, 0x10, 0x24, 0x1c0],  -- 325
  [0x1, 0x10, 0x24, 0x1c2],  -- 326
  [0x1, 0x10, 0x60, 0x84],  -- 327
  [0x1, 0x10, 0x60, 0x8c],  -- 328
  [0x1, 0x10, 0x60, 0xa4],  -- 329
  [0x1, 0x10, 0x60, 0x102],  -- 330
  [0x1, 0x10, 0x60, 0x122],  -- 331
  [0x1, 0x10, 0x60, 0x128],  -- 332
  [0x1, 0x10, 0x60, 0x12a],  -- 333
  [0x1, 0x10, 0x62, 0x8c],  -- 334
  [0x1, 0x10, 0x62, 0xa4],  -- 335
  [0x1, 0x10, 0x62, 0x100],  -- 336
  [0x1, 0x10, 0x62, 0x102],  -- 337
  [0x1, 0x10, 0x62, 0x120],  -- 338
  [0x1, 0x10, 0x62, 0x128],  -- 339
  [0x1, 0x10, 0x64, 0x102],  -- 340
  [0x1, 0x10, 0x64, 0x122],  -- 341
  [0x1, 0x10, 0x64, 0x128],  -- 342
  [0x1, 0x10, 0x64, 0x12a],  -- 343
  [0x1, 0x10, 0x64, 0x182],  -- 344
  [0x1, 0x10, 0x64, 0x1a0],  -- 345
  [0x1, 0x10, 0x64, 0x1a8],  -- 346
  [0x1, 0x10, 0xe4, 0x102],  -- 347
  [0x1, 0x10, 0xe4, 0x106],  -- 348
  [0x1, 0x10, 0xe4, 0x124],  -- 349
  [0x1, 0x10, 0xe4, 0x126],  -- 350
  [0x1, 0x10, 0xe4, 0x12e],  -- 351
  [0x1, 0x14, 0x26, 0x88],  -- 352
  [0x1, 0x14, 0x26, 0xc4],  -- 353
  [0x1, 0x14, 0x60, 0x88],  -- 354
  [0x1, 0x14, 0x60, 0xa4],  -- 355
  [0x1, 0x14, 0x60, 0x122],  -- 356
  [0x1, 0x14, 0x60, 0x12a],  -- 357
  [0x1, 0x14, 0x60, 0x182],  -- 358
  [0x1, 0x14, 0x60, 0x1a8],  -- 359
  [0x1, 0x14, 0x64, 0xa0],  -- 360
  [0x1, 0x14, 0x64, 0x12a],  -- 361
  [0x1, 0x14, 0x66, 0x128],  -- 362
  [0x1, 0x14, 0xa0, 0x106],  -- 363
  [0x1, 0x14, 0xa0, 0x108],  -- 364
  [0x1, 0x14, 0xa0, 0x10a],  -- 365
  [0x1, 0x14, 0xa0, 0x10c],  -- 366
  [0x1, 0x14, 0xa0, 0x10e],  -- 367
  [0x1, 0x14, 0xa0, 0x142],  -- 368
  [0x1, 0x14, 0xa0, 0x146],  -- 369
  [0x1, 0x14, 0xa0, 0x14e],  -- 370
  [0x1, 0x14, 0xe0, 0x122],  -- 371
  [0x1, 0x14, 0xe0, 0x12a],  -- 372
  [0x1, 0x14, 0xe0, 0x12c],  -- 373
  [0x1, 0x54, 0xa0, 0x11a],  -- 374
  [0x1, 0x54, 0xa0, 0x12a],  -- 375
  [0xa, 0x13, 0x44, 0xa0],  -- 376
  [0xa, 0x13, 0x44, 0xa1],  -- 377
  [0xa, 0x13, 0x44, 0xa2],  -- 378
  [0xa, 0x13, 0x44, 0xa4],  -- 379
  [0xa, 0x13, 0x44, 0x102],  -- 380
  [0xa, 0x13, 0x44, 0x105],  -- 381
  [0xa, 0x13, 0x44, 0x106],  -- 382
  [0xa, 0x13, 0x44, 0x121],  -- 383
  [0xa, 0x14, 0x23, 0x44],  -- 384
  [0xa, 0x14, 0x44, 0xa0],  -- 385
  [0xa, 0x14, 0x44, 0xa1],  -- 386
  [0xa, 0x14, 0x44, 0xa2],  -- 387
  [0xa, 0x14, 0x44, 0xa4],  -- 388
  [0xa, 0x14, 0x44, 0xa6],  -- 389
  [0xa, 0x14, 0x44, 0xa7],  -- 390
  [0xa, 0x14, 0x44, 0x102],  -- 391
  [0xa, 0x14, 0x44, 0x103],  -- 392
  [0xa, 0x14, 0x44, 0x106],  -- 393
  [0xa, 0x14, 0x44, 0x121],  -- 394
  [0xa, 0x14, 0x60, 0x83],  -- 395
  [0xa, 0x14, 0x60, 0x85],  -- 396
  [0xa, 0x14, 0x60, 0x87],  -- 397
  [0xa, 0x14, 0x60, 0xa1],  -- 398
  [0xa, 0x14, 0x60, 0xa4],  -- 399
  [0xa, 0x14, 0x60, 0x103],  -- 400
  [0xa, 0x14, 0x60, 0x105],  -- 401
  [0xa, 0x14, 0x60, 0x187],  -- 402
  [0xa, 0x44, 0xa1, 0x130],  -- 403
  [0xa, 0x44, 0xa2, 0x135],  -- 404
  [0xa, 0x44, 0xb2, 0x117],  -- 405
  [0xa, 0x44, 0xb3, 0x114],  -- 406
  [0xa, 0x54, 0xa3, 0x101],  -- 407
  [0xa, 0x54, 0xa3, 0x106],  -- 408
  [0xa, 0x60, 0xa5, 0x114],  -- 409
  -- row 3
  [0x1, 0x2, 0x4],  -- 410
  [0x1, 0x2, 0x8],  -- 411
  [0x1, 0x2, 0xc],  -- 412
  [0x1, 0x2, 0x20],  -- 413
  [0x1, 0x2, 0x50],  -- 414
  [0x1, 0x2, 0x54],  -- 415
  [0x1, 0x2, 0x60],  -- 416
  [0x1, 0xa, 0x10],  -- 417
  [0x1, 0xa, 0x14],  -- 418
  [0x1, 0xa, 0x20],  -- 419
  [0x1, 0xa, 0x44],  -- 420
  [0x1, 0xa, 0x54],  -- 421
  [0x1, 0xa, 0x60],  -- 422
  [0x1, 0xa, 0xa0],  -- 423
  [0x1, 0xa, 0x100],  -- 424
  [0x1, 0xa, 0x102],  -- 425
  [0x1, 0xa, 0x110],  -- 426
  [0x1, 0x10, 0x24],  -- 427
  [0x1, 0x10, 0x60],  -- 428
  [0x1, 0x10, 0x62],  -- 429
  [0x1, 0x10, 0x64],  -- 430
  [0x1, 0x10, 0xe4],  -- 431
  [0x1, 0x10, 0x100],  -- 432
  [0x1, 0x10, 0x102],  -- 433
  [0x1, 0x10, 0x10a],  -- 434
  [0x1, 0x14, 0x26],  -- 435
  [0x1, 0x14, 0x60],  -- 436
  [0x1, 0x14, 0x64],  -- 437
  [0x1, 0x14, 0x66],  -- 438
  [0x1, 0x14, 0xa0],  -- 439
  [0x1, 0x14, 0xe0],  -- 440
  [0x1, 0x14, 0x102],  -- 441
  [0x1, 0x14, 0x108],  -- 442
  [0x1, 0x14, 0x10a],  -- 443
  [0x1, 0x54, 0xa0],  -- 444
  [0x1, 0x54, 0x10a],  -- 445
  [0x1, 0xa0, 0x130],  -- 446
  [0x1, 0xa0, 0x132],  -- 447
  [0x1, 0xa0, 0x13a],  -- 448
  [0x1, 0xa0, 0x13c],  -- 449
  [0xa, 0x13, 0x44],  -- 450
  [0xa, 0x13, 0x101],  -- 451
  [0xa, 0x14, 0x23],  -- 452
  [0xa, 0x14, 0x44],  -- 453
  [0xa, 0x14, 0x60],  -- 454
  [0xa, 0x14, 0x81],  -- 455
  [0xa, 0x14, 0xa1],  -- 456
  [0xa, 0x14, 0x1c1],  -- 457
  [0xa, 0x14, 0x1c2],  -- 458
  [0xa, 0x44, 0xa0],  -- 459
  [0xa, 0x44, 0xa1],  -- 460
  [0xa, 0x44, 0xa2],  -- 461
  [0xa, 0x44, 0xb2],  -- 462
  [0xa, 0x44, 0xb3],  -- 463
  [0xa, 0x44, 0xb4],  -- 464
  [0xa, 0x44, 0x130],  -- 465
  [0xa, 0x44, 0x131],  -- 466
  [0xa, 0x54, 0xa3],  -- 467
  [0xa, 0x54, 0xa4],  -- 468
  [0xa, 0x54, 0x102],  -- 469
  [0xa, 0x54, 0x103],  -- 470
  [0xa, 0x54, 0x121],  -- 471
  [0xa, 0x54, 0x122],  -- 472
  [0xa, 0x54, 0x125],  -- 473
  [0xa, 0x54, 0x126],  -- 474
  [0xa, 0x60, 0xa5],  -- 475
  [0xa, 0x60, 0x114],  -- 476
  [0x54, 0xa3, 0x11e],  -- 477
  -- row 2
  [0x1, 0x2],  -- 478
  [0x1, 0xa],  -- 479
  [0x1, 0x10],  -- 480
  [0x1, 0x14],  -- 481
  [0x1, 0x54],  -- 482
  [0x1, 0xa0],  -- 483
  [0xa, 0x13],  -- 484
  [0xa, 0x14],  -- 485
  [0xa, 0x44],  -- 486
  [0xa, 0x54],  -- 487
  [0xa, 0x60],  -- 488
  [0xa, 0x102],  -- 489
  [0xa, 0x113],  -- 490
  [0x54, 0xa3],  -- 491
  -- row 1
  [0x1],  -- 492
  [0xa],  -- 493
  [0x54],  -- 494
  -- row 0
  []  -- 495
]

def conditions_of_element (i : Nat) := (wang_table[i]!).map mask_matrix

def TableAtMost (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  ∃ L : Decomposition, IsValidTableDecomposition conditions L ∧ L.length ≤ n

/-- No decomposition with fewer than `n` columns works on bits under the conditions. -/
def TableAtLeast (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  ∀ L : Decomposition, IsValidTableDecomposition conditions L → n ≤ L.length

/-- Both: `n` is the fewest columns a decomposition needs to work on bits under the conditions. -/
def TableExactly (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  TableAtMost conditions n ∧ TableAtLeast conditions n

def row_8_exact : Prop :=
    TableExactly (conditions_of_element 1) 3 ∧
    TableExactly (conditions_of_element 2) 6 ∧
    TableExactly (conditions_of_element 3) 9

def row_7_exact : Prop :=
    TableExactly (conditions_of_element 4) 6 ∧
    TableExactly (conditions_of_element 5) 9 ∧
    TableExactly (conditions_of_element 6) 6 ∧
    TableExactly (conditions_of_element 7) 9 ∧
    TableExactly (conditions_of_element 8) 9 ∧
    TableExactly (conditions_of_element 9) 9 ∧
    TableExactly (conditions_of_element 10) 12 ∧
    TableExactly (conditions_of_element 11) 12 ∧
    TableExactly (conditions_of_element 12) 9 ∧
    TableExactly (conditions_of_element 13) 12 ∧
    TableExactly (conditions_of_element 14) 12 ∧
    TableExactly (conditions_of_element 15) 9 ∧
    TableExactly (conditions_of_element 16) 12 ∧
    TableExactly (conditions_of_element 17) 14

def row_6_exact : Prop :=
    TableExactly (conditions_of_element 18) 9 ∧
    TableExactly (conditions_of_element 19) 9 ∧
    TableExactly (conditions_of_element 20) 12 ∧
    TableExactly (conditions_of_element 21) 9 ∧
    TableExactly (conditions_of_element 22) 9 ∧
    TableExactly (conditions_of_element 23) 12 ∧
    TableExactly (conditions_of_element 24) 12 ∧
    TableExactly (conditions_of_element 25) 12 ∧
    TableExactly (conditions_of_element 26) 9 ∧
    TableExactly (conditions_of_element 27) 12 ∧
    TableExactly (conditions_of_element 28) 13 ∧
    TableExactly (conditions_of_element 29) 15 ∧
    TableExactly (conditions_of_element 30) 12 ∧
    TableExactly (conditions_of_element 31) 15 ∧
    TableExactly (conditions_of_element 32) 12 ∧
    TableExactly (conditions_of_element 33) 15 ∧
    TableExactly (conditions_of_element 34) 14 ∧
    TableExactly (conditions_of_element 35) 15 ∧
    TableExactly (conditions_of_element 36) 14 ∧
    TableExactly (conditions_of_element 37) 12 ∧
    TableExactly (conditions_of_element 38) 12 ∧
    TableExactly (conditions_of_element 39) 12 ∧
    TableExactly (conditions_of_element 40) 12 ∧
    TableExactly (conditions_of_element 41) 12 ∧
    TableExactly (conditions_of_element 42) 9 ∧
    TableExactly (conditions_of_element 43) 12 ∧
    TableExactly (conditions_of_element 44) 12 ∧
    TableExactly (conditions_of_element 45) 15 ∧
    TableExactly (conditions_of_element 46) 12 ∧
    TableExactly (conditions_of_element 47) 15 ∧
    TableExactly (conditions_of_element 48) 12 ∧
    TableExactly (conditions_of_element 49) 12 ∧
    TableExactly (conditions_of_element 50) 14 ∧
    TableExactly (conditions_of_element 51) 14 ∧
    TableExactly (conditions_of_element 52) 12 ∧
    TableExactly (conditions_of_element 53) 12 ∧
    TableExactly (conditions_of_element 54) 12 ∧
    TableExactly (conditions_of_element 55) 14 ∧
    TableExactly (conditions_of_element 56) 14 ∧
    TableExactly (conditions_of_element 57) 15 ∧
    TableExactly (conditions_of_element 58) 12 ∧
    TableExactly (conditions_of_element 59) 12 ∧
    TableExactly (conditions_of_element 60) 12 ∧
    TableExactly (conditions_of_element 61) 12 ∧
    TableExactly (conditions_of_element 62) 14 ∧
    TableExactly (conditions_of_element 63) 15 ∧
    TableExactly (conditions_of_element 64) 16 ∧
    TableExactly (conditions_of_element 65) 15 ∧
    TableExactly (conditions_of_element 66) 12 ∧
    TableExactly (conditions_of_element 67) 15 ∧
    TableExactly (conditions_of_element 68) 15 ∧
    TableExactly (conditions_of_element 69) 15 ∧
    TableExactly (conditions_of_element 70) 14 ∧
    TableExactly (conditions_of_element 71) 14 ∧
    TableExactly (conditions_of_element 72) 15 ∧
    TableExactly (conditions_of_element 73) 12 ∧
    TableExactly (conditions_of_element 74) 14 ∧
    TableExactly (conditions_of_element 75) 16 ∧
    TableExactly (conditions_of_element 76) 15 ∧
    TableExactly (conditions_of_element 77) 15 ∧
    TableExactly (conditions_of_element 78) 14 ∧
    TableExactly (conditions_of_element 79) 15 ∧
    TableExactly (conditions_of_element 80) 15 ∧
    TableExactly (conditions_of_element 81) 15 ∧
    TableExactly (conditions_of_element 82) 15 ∧
    TableExactly (conditions_of_element 83) 15 ∧
    TableExactly (conditions_of_element 84) 15 ∧
    TableExactly (conditions_of_element 85) 18

def row_5_exact : Prop :=
    TableExactly (conditions_of_element 86) 12 ∧
    TableExactly (conditions_of_element 87) 11 ∧
    TableExactly (conditions_of_element 88) 14 ∧
    TableExactly (conditions_of_element 89) 12 ∧
    TableExactly (conditions_of_element 90) 12 ∧
    TableExactly (conditions_of_element 91) 14 ∧
    TableExactly (conditions_of_element 92) 14 ∧
    TableExactly (conditions_of_element 93) 15 ∧
    TableExactly (conditions_of_element 94) 12 ∧
    TableExactly (conditions_of_element 95) 15 ∧
    TableExactly (conditions_of_element 96) 17 ∧
    TableExactly (conditions_of_element 97) 17 ∧
    TableExactly (conditions_of_element 98) 15 ∧
    TableExactly (conditions_of_element 99) 15 ∧
    TableExactly (conditions_of_element 100) 15 ∧
    TableExactly (conditions_of_element 101) 15 ∧
    TableExactly (conditions_of_element 102) 12 ∧
    TableExactly (conditions_of_element 103) 15 ∧
    TableExactly (conditions_of_element 104) 12 ∧
    TableExactly (conditions_of_element 105) 15 ∧
    TableExactly (conditions_of_element 106) 15 ∧
    TableExactly (conditions_of_element 107) 15 ∧
    TableExactly (conditions_of_element 108) 15 ∧
    TableExactly (conditions_of_element 109) 15 ∧
    TableExactly (conditions_of_element 110) 15 ∧
    TableExactly (conditions_of_element 111) 15 ∧
    TableExactly (conditions_of_element 112) 15 ∧
    TableExactly (conditions_of_element 113) 15 ∧
    TableExactly (conditions_of_element 114) 15 ∧
    TableExactly (conditions_of_element 115) 12 ∧
    TableExactly (conditions_of_element 116) 15 ∧
    TableExactly (conditions_of_element 117) 15 ∧
    TableExactly (conditions_of_element 118) 15 ∧
    TableExactly (conditions_of_element 119) 14 ∧
    TableExactly (conditions_of_element 120) 15 ∧
    TableExactly (conditions_of_element 121) 14 ∧
    TableExactly (conditions_of_element 122) 17 ∧
    TableExactly (conditions_of_element 123) 17 ∧
    TableExactly (conditions_of_element 124) 15 ∧
    TableExactly (conditions_of_element 125) 17 ∧
    TableExactly (conditions_of_element 126) 15 ∧
    TableExactly (conditions_of_element 127) 17 ∧
    TableExactly (conditions_of_element 128) 15 ∧
    TableExactly (conditions_of_element 129) 15 ∧
    TableExactly (conditions_of_element 130) 15 ∧
    TableExactly (conditions_of_element 131) 14 ∧
    TableExactly (conditions_of_element 132) 17 ∧
    TableExactly (conditions_of_element 133) 15 ∧
    TableExactly (conditions_of_element 134) 15 ∧
    TableExactly (conditions_of_element 135) 12 ∧
    TableExactly (conditions_of_element 136) 15 ∧
    TableExactly (conditions_of_element 137) 15 ∧
    TableExactly (conditions_of_element 138) 12 ∧
    TableExactly (conditions_of_element 139) 15 ∧
    TableExactly (conditions_of_element 140) 14 ∧
    TableExactly (conditions_of_element 141) 15 ∧
    TableExactly (conditions_of_element 142) 15 ∧
    TableExactly (conditions_of_element 143) 14 ∧
    TableExactly (conditions_of_element 144) 15 ∧
    TableExactly (conditions_of_element 145) 16 ∧
    TableExactly (conditions_of_element 146) 17 ∧
    TableExactly (conditions_of_element 147) 17 ∧
    TableExactly (conditions_of_element 148) 15 ∧
    TableExactly (conditions_of_element 149) 15 ∧
    TableExactly (conditions_of_element 151) 15 ∧
    TableExactly (conditions_of_element 152) 16 ∧
    TableExactly (conditions_of_element 153) 15 ∧
    TableExactly (conditions_of_element 154) 15 ∧
    TableExactly (conditions_of_element 155) 15 ∧
    TableExactly (conditions_of_element 156) 16 ∧
    TableExactly (conditions_of_element 157) 15 ∧
    TableExactly (conditions_of_element 158) 15 ∧
    TableExactly (conditions_of_element 160) 17 ∧
    TableExactly (conditions_of_element 161) 17 ∧
    TableExactly (conditions_of_element 162) 17 ∧
    TableExactly (conditions_of_element 163) 15 ∧
    TableExactly (conditions_of_element 164) 17 ∧
    TableExactly (conditions_of_element 165) 15 ∧
    TableExactly (conditions_of_element 166) 17 ∧
    TableExactly (conditions_of_element 167) 15 ∧
    TableExactly (conditions_of_element 168) 15 ∧
    TableExactly (conditions_of_element 169) 15 ∧
    TableExactly (conditions_of_element 170) 15 ∧
    TableExactly (conditions_of_element 171) 15 ∧
    TableExactly (conditions_of_element 172) 16 ∧
    TableExactly (conditions_of_element 173) 17 ∧
    TableExactly (conditions_of_element 174) 15 ∧
    TableExactly (conditions_of_element 175) 17 ∧
    TableExactly (conditions_of_element 176) 15 ∧
    TableExactly (conditions_of_element 177) 15 ∧
    TableExactly (conditions_of_element 178) 17 ∧
    TableExactly (conditions_of_element 179) 15 ∧
    TableExactly (conditions_of_element 180) 16 ∧
    TableExactly (conditions_of_element 181) 17 ∧
    TableExactly (conditions_of_element 182) 16 ∧
    TableExactly (conditions_of_element 183) 15 ∧
    TableExactly (conditions_of_element 184) 17 ∧
    TableExactly (conditions_of_element 186) 15 ∧
    TableExactly (conditions_of_element 187) 15 ∧
    TableExactly (conditions_of_element 188) 16 ∧
    TableExactly (conditions_of_element 189) 15 ∧
    TableExactly (conditions_of_element 190) 15 ∧
    TableExactly (conditions_of_element 191) 14 ∧
    TableExactly (conditions_of_element 192) 15 ∧
    TableExactly (conditions_of_element 193) 15 ∧
    TableExactly (conditions_of_element 194) 17 ∧
    TableExactly (conditions_of_element 195) 16 ∧
    TableExactly (conditions_of_element 196) 17 ∧
    TableExactly (conditions_of_element 197) 15 ∧
    TableExactly (conditions_of_element 198) 15 ∧
    TableExactly (conditions_of_element 199) 15 ∧
    TableExactly (conditions_of_element 200) 16 ∧
    TableExactly (conditions_of_element 201) 16 ∧
    TableExactly (conditions_of_element 208) 17 ∧
    TableExactly (conditions_of_element 209) 16 ∧
    TableExactly (conditions_of_element 211) 17 ∧
    TableExactly (conditions_of_element 214) 17 ∧
    TableExactly (conditions_of_element 215) 15 ∧
    TableExactly (conditions_of_element 216) 17 ∧
    TableExactly (conditions_of_element 217) 17 ∧
    TableExactly (conditions_of_element 219) 12 ∧
    TableExactly (conditions_of_element 220) 15 ∧
    TableExactly (conditions_of_element 221) 16 ∧
    TableExactly (conditions_of_element 222) 15 ∧
    TableExactly (conditions_of_element 223) 15 ∧
    TableExactly (conditions_of_element 224) 15 ∧
    TableExactly (conditions_of_element 225) 17 ∧
    TableExactly (conditions_of_element 226) 15 ∧
    TableExactly (conditions_of_element 227) 15 ∧
    TableExactly (conditions_of_element 228) 15 ∧
    TableExactly (conditions_of_element 229) 17 ∧
    TableExactly (conditions_of_element 230) 17 ∧
    TableExactly (conditions_of_element 231) 15 ∧
    TableExactly (conditions_of_element 233) 15 ∧
    TableExactly (conditions_of_element 235) 17 ∧
    TableExactly (conditions_of_element 238) 17 ∧
    TableExactly (conditions_of_element 243) 18 ∧
    TableExactly (conditions_of_element 247) 18

def row_5_bounds : Prop :=
    (TableAtLeast (conditions_of_element 150) 16 ∧ TableAtMost (conditions_of_element 150) 17) ∧
    (TableAtLeast (conditions_of_element 159) 17 ∧ TableAtMost (conditions_of_element 159) 18) ∧
    (TableAtLeast (conditions_of_element 185) 16 ∧ TableAtMost (conditions_of_element 185) 17) ∧
    (TableAtLeast (conditions_of_element 202) 17 ∧ TableAtMost (conditions_of_element 202) 18) ∧
    (TableAtLeast (conditions_of_element 203) 17 ∧ TableAtMost (conditions_of_element 203) 18) ∧
    (TableAtLeast (conditions_of_element 204) 17 ∧ TableAtMost (conditions_of_element 204) 18) ∧
    (TableAtLeast (conditions_of_element 205) 17 ∧ TableAtMost (conditions_of_element 205) 18) ∧
    (TableAtLeast (conditions_of_element 206) 16 ∧ TableAtMost (conditions_of_element 206) 17) ∧
    (TableAtLeast (conditions_of_element 207) 17 ∧ TableAtMost (conditions_of_element 207) 18) ∧
    (TableAtLeast (conditions_of_element 210) 17 ∧ TableAtMost (conditions_of_element 210) 18) ∧
    (TableAtLeast (conditions_of_element 212) 17 ∧ TableAtMost (conditions_of_element 212) 18) ∧
    (TableAtLeast (conditions_of_element 213) 17 ∧ TableAtMost (conditions_of_element 213) 18) ∧
    (TableAtLeast (conditions_of_element 218) 17 ∧ TableAtMost (conditions_of_element 218) 18) ∧
    (TableAtLeast (conditions_of_element 232) 16 ∧ TableAtMost (conditions_of_element 232) 17) ∧
    (TableAtLeast (conditions_of_element 234) 16 ∧ TableAtMost (conditions_of_element 234) 17) ∧
    (TableAtLeast (conditions_of_element 236) 17 ∧ TableAtMost (conditions_of_element 236) 18) ∧
    (TableAtLeast (conditions_of_element 237) 17 ∧ TableAtMost (conditions_of_element 237) 18) ∧
    (TableAtLeast (conditions_of_element 239) 17 ∧ TableAtMost (conditions_of_element 239) 18) ∧
    (TableAtLeast (conditions_of_element 240) 17 ∧ TableAtMost (conditions_of_element 240) 18) ∧
    (TableAtLeast (conditions_of_element 241) 17 ∧ TableAtMost (conditions_of_element 241) 18) ∧
    (TableAtLeast (conditions_of_element 242) 17 ∧ TableAtMost (conditions_of_element 242) 18) ∧
    (TableAtLeast (conditions_of_element 244) 17 ∧ TableAtMost (conditions_of_element 244) 18) ∧
    (TableAtLeast (conditions_of_element 245) 16 ∧ TableAtMost (conditions_of_element 245) 18) ∧
    (TableAtLeast (conditions_of_element 246) 17 ∧ TableAtMost (conditions_of_element 246) 18)

def row_4_exact : Prop :=
    TableExactly (conditions_of_element 248) 14 ∧
    TableExactly (conditions_of_element 249) 14 ∧
    TableExactly (conditions_of_element 250) 15 ∧
    TableExactly (conditions_of_element 251) 17 ∧
    TableExactly (conditions_of_element 252) 15 ∧
    TableExactly (conditions_of_element 253) 17 ∧
    TableExactly (conditions_of_element 254) 17 ∧
    TableExactly (conditions_of_element 255) 17 ∧
    TableExactly (conditions_of_element 256) 15 ∧
    TableExactly (conditions_of_element 257) 15 ∧
    TableExactly (conditions_of_element 258) 15 ∧
    TableExactly (conditions_of_element 259) 16 ∧
    TableExactly (conditions_of_element 260) 17 ∧
    TableExactly (conditions_of_element 261) 17 ∧
    TableExactly (conditions_of_element 262) 17 ∧
    TableExactly (conditions_of_element 263) 17 ∧
    TableExactly (conditions_of_element 264) 16 ∧
    TableExactly (conditions_of_element 265) 17 ∧
    TableExactly (conditions_of_element 266) 15 ∧
    TableExactly (conditions_of_element 268) 14 ∧
    TableExactly (conditions_of_element 269) 17 ∧
    TableExactly (conditions_of_element 270) 15 ∧
    TableExactly (conditions_of_element 271) 15 ∧
    TableExactly (conditions_of_element 272) 17 ∧
    TableExactly (conditions_of_element 273) 17 ∧
    TableExactly (conditions_of_element 274) 17 ∧
    TableExactly (conditions_of_element 275) 17 ∧
    TableExactly (conditions_of_element 276) 17 ∧
    TableExactly (conditions_of_element 277) 17 ∧
    TableExactly (conditions_of_element 278) 17 ∧
    TableExactly (conditions_of_element 280) 17 ∧
    TableExactly (conditions_of_element 282) 17 ∧
    TableExactly (conditions_of_element 283) 17 ∧
    TableExactly (conditions_of_element 285) 18 ∧
    TableExactly (conditions_of_element 286) 17 ∧
    TableExactly (conditions_of_element 287) 18 ∧
    TableExactly (conditions_of_element 289) 18 ∧
    TableExactly (conditions_of_element 290) 18 ∧
    TableExactly (conditions_of_element 294) 17 ∧
    TableExactly (conditions_of_element 296) 17 ∧
    TableExactly (conditions_of_element 299) 17 ∧
    TableExactly (conditions_of_element 301) 18 ∧
    TableExactly (conditions_of_element 302) 18 ∧
    TableExactly (conditions_of_element 306) 18 ∧
    TableExactly (conditions_of_element 307) 18 ∧
    TableExactly (conditions_of_element 308) 17 ∧
    TableExactly (conditions_of_element 309) 18 ∧
    TableExactly (conditions_of_element 310) 18 ∧
    TableExactly (conditions_of_element 312) 18 ∧
    TableExactly (conditions_of_element 314) 18 ∧
    TableExactly (conditions_of_element 315) 17 ∧
    TableExactly (conditions_of_element 316) 18 ∧
    TableExactly (conditions_of_element 319) 17 ∧
    TableExactly (conditions_of_element 320) 18 ∧
    TableExactly (conditions_of_element 322) 18 ∧
    TableExactly (conditions_of_element 323) 15 ∧
    TableExactly (conditions_of_element 325) 15 ∧
    TableExactly (conditions_of_element 326) 15 ∧
    TableExactly (conditions_of_element 327) 15 ∧
    TableExactly (conditions_of_element 328) 17 ∧
    TableExactly (conditions_of_element 329) 17 ∧
    TableExactly (conditions_of_element 330) 17 ∧
    TableExactly (conditions_of_element 331) 15 ∧
    TableExactly (conditions_of_element 332) 17 ∧
    TableExactly (conditions_of_element 333) 17 ∧
    TableExactly (conditions_of_element 341) 17 ∧
    TableExactly (conditions_of_element 342) 17 ∧
    TableExactly (conditions_of_element 344) 17 ∧
    TableExactly (conditions_of_element 345) 15 ∧
    TableExactly (conditions_of_element 346) 17 ∧
    TableExactly (conditions_of_element 347) 17 ∧
    TableExactly (conditions_of_element 348) 17 ∧
    TableExactly (conditions_of_element 349) 15 ∧
    TableExactly (conditions_of_element 350) 17 ∧
    TableExactly (conditions_of_element 351) 17 ∧
    TableExactly (conditions_of_element 352) 18 ∧
    TableExactly (conditions_of_element 353) 18 ∧
    TableExactly (conditions_of_element 354) 18 ∧
    TableExactly (conditions_of_element 357) 18 ∧
    TableExactly (conditions_of_element 358) 18 ∧
    TableExactly (conditions_of_element 359) 18 ∧
    TableExactly (conditions_of_element 360) 17 ∧
    TableExactly (conditions_of_element 362) 18 ∧
    TableExactly (conditions_of_element 366) 18 ∧
    TableExactly (conditions_of_element 367) 18 ∧
    TableExactly (conditions_of_element 368) 18 ∧
    TableExactly (conditions_of_element 372) 18 ∧
    TableExactly (conditions_of_element 373) 18 ∧
    TableExactly (conditions_of_element 376) 18 ∧
    TableExactly (conditions_of_element 377) 18 ∧
    TableExactly (conditions_of_element 380) 18 ∧
    TableExactly (conditions_of_element 381) 18 ∧
    TableExactly (conditions_of_element 383) 18 ∧
    TableExactly (conditions_of_element 385) 18 ∧
    TableExactly (conditions_of_element 388) 18 ∧
    TableExactly (conditions_of_element 389) 18 ∧
    TableExactly (conditions_of_element 393) 18 ∧
    TableExactly (conditions_of_element 396) 18 ∧
    TableExactly (conditions_of_element 397) 18 ∧
    TableExactly (conditions_of_element 398) 18

def row_4_bounds : Prop :=
    (TableAtLeast (conditions_of_element 267) 16 ∧ TableAtMost (conditions_of_element 267) 17) ∧
    (TableAtLeast (conditions_of_element 279) 17 ∧ TableAtMost (conditions_of_element 279) 18) ∧
    (TableAtLeast (conditions_of_element 281) 16 ∧ TableAtMost (conditions_of_element 281) 17) ∧
    (TableAtLeast (conditions_of_element 284) 18 ∧ TableAtMost (conditions_of_element 284) 19) ∧
    (TableAtLeast (conditions_of_element 288) 17 ∧ TableAtMost (conditions_of_element 288) 18) ∧
    (TableAtLeast (conditions_of_element 291) 17 ∧ TableAtMost (conditions_of_element 291) 18) ∧
    (TableAtLeast (conditions_of_element 292) 16 ∧ TableAtMost (conditions_of_element 292) 17) ∧
    (TableAtLeast (conditions_of_element 293) 17 ∧ TableAtMost (conditions_of_element 293) 18) ∧
    (TableAtLeast (conditions_of_element 295) 17 ∧ TableAtMost (conditions_of_element 295) 18) ∧
    (TableAtLeast (conditions_of_element 297) 17 ∧ TableAtMost (conditions_of_element 297) 18) ∧
    (TableAtLeast (conditions_of_element 298) 16 ∧ TableAtMost (conditions_of_element 298) 17) ∧
    (TableAtLeast (conditions_of_element 300) 17 ∧ TableAtMost (conditions_of_element 300) 18) ∧
    (TableAtLeast (conditions_of_element 303) 18 ∧ TableAtMost (conditions_of_element 303) 19) ∧
    (TableAtLeast (conditions_of_element 304) 17 ∧ TableAtMost (conditions_of_element 304) 18) ∧
    (TableAtLeast (conditions_of_element 305) 18 ∧ TableAtMost (conditions_of_element 305) 19) ∧
    (TableAtLeast (conditions_of_element 311) 17 ∧ TableAtMost (conditions_of_element 311) 18) ∧
    (TableAtLeast (conditions_of_element 313) 17 ∧ TableAtMost (conditions_of_element 313) 18) ∧
    (TableAtLeast (conditions_of_element 317) 16 ∧ TableAtMost (conditions_of_element 317) 17) ∧
    (TableAtLeast (conditions_of_element 318) 17 ∧ TableAtMost (conditions_of_element 318) 18) ∧
    (TableAtLeast (conditions_of_element 321) 18 ∧ TableAtMost (conditions_of_element 321) 19) ∧
    (TableAtLeast (conditions_of_element 324) 16 ∧ TableAtMost (conditions_of_element 324) 17) ∧
    (TableAtLeast (conditions_of_element 334) 17 ∧ TableAtMost (conditions_of_element 334) 18) ∧
    (TableAtLeast (conditions_of_element 335) 17 ∧ TableAtMost (conditions_of_element 335) 18) ∧
    (TableAtLeast (conditions_of_element 336) 16 ∧ TableAtMost (conditions_of_element 336) 17) ∧
    (TableAtLeast (conditions_of_element 337) 17 ∧ TableAtMost (conditions_of_element 337) 18) ∧
    (TableAtLeast (conditions_of_element 338) 16 ∧ TableAtMost (conditions_of_element 338) 17) ∧
    (TableAtLeast (conditions_of_element 339) 17 ∧ TableAtMost (conditions_of_element 339) 18) ∧
    (TableAtLeast (conditions_of_element 340) 17 ∧ TableAtMost (conditions_of_element 340) 18) ∧
    (TableAtLeast (conditions_of_element 343) 17 ∧ TableAtMost (conditions_of_element 343) 18) ∧
    (TableAtLeast (conditions_of_element 355) 17 ∧ TableAtMost (conditions_of_element 355) 18) ∧
    (TableAtLeast (conditions_of_element 356) 17 ∧ TableAtMost (conditions_of_element 356) 18) ∧
    (TableAtLeast (conditions_of_element 361) 17 ∧ TableAtMost (conditions_of_element 361) 18) ∧
    (TableAtLeast (conditions_of_element 363) 17 ∧ TableAtMost (conditions_of_element 363) 18) ∧
    (TableAtLeast (conditions_of_element 364) 17 ∧ TableAtMost (conditions_of_element 364) 18) ∧
    (TableAtLeast (conditions_of_element 365) 17 ∧ TableAtMost (conditions_of_element 365) 18) ∧
    (TableAtLeast (conditions_of_element 369) 17 ∧ TableAtMost (conditions_of_element 369) 18) ∧
    (TableAtLeast (conditions_of_element 370) 17 ∧ TableAtMost (conditions_of_element 370) 18) ∧
    (TableAtLeast (conditions_of_element 371) 17 ∧ TableAtMost (conditions_of_element 371) 18) ∧
    (TableAtLeast (conditions_of_element 374) 17 ∧ TableAtMost (conditions_of_element 374) 18) ∧
    (TableAtLeast (conditions_of_element 375) 17 ∧ TableAtMost (conditions_of_element 375) 19) ∧
    (TableAtLeast (conditions_of_element 378) 18 ∧ TableAtMost (conditions_of_element 378) 19) ∧
    (TableAtLeast (conditions_of_element 379) 18 ∧ TableAtMost (conditions_of_element 379) 19) ∧
    (TableAtLeast (conditions_of_element 382) 18 ∧ TableAtMost (conditions_of_element 382) 19) ∧
    (TableAtLeast (conditions_of_element 384) 18 ∧ TableAtMost (conditions_of_element 384) 19) ∧
    (TableAtLeast (conditions_of_element 386) 18 ∧ TableAtMost (conditions_of_element 386) 19) ∧
    (TableAtLeast (conditions_of_element 387) 18 ∧ TableAtMost (conditions_of_element 387) 19) ∧
    (TableAtLeast (conditions_of_element 390) 18 ∧ TableAtMost (conditions_of_element 390) 19) ∧
    (TableAtLeast (conditions_of_element 391) 17 ∧ TableAtMost (conditions_of_element 391) 18) ∧
    (TableAtLeast (conditions_of_element 392) 18 ∧ TableAtMost (conditions_of_element 392) 19) ∧
    (TableAtLeast (conditions_of_element 394) 18 ∧ TableAtMost (conditions_of_element 394) 19) ∧
    (TableAtLeast (conditions_of_element 395) 18 ∧ TableAtMost (conditions_of_element 395) 19) ∧
    (TableAtLeast (conditions_of_element 399) 17 ∧ TableAtMost (conditions_of_element 399) 18) ∧
    (TableAtLeast (conditions_of_element 400) 18 ∧ TableAtMost (conditions_of_element 400) 19) ∧
    (TableAtLeast (conditions_of_element 401) 18 ∧ TableAtMost (conditions_of_element 401) 20) ∧
    (TableAtLeast (conditions_of_element 402) 18 ∧ TableAtMost (conditions_of_element 402) 20) ∧
    (TableAtLeast (conditions_of_element 403) 17 ∧ TableAtMost (conditions_of_element 403) 18) ∧
    (TableAtLeast (conditions_of_element 404) 18 ∧ TableAtMost (conditions_of_element 404) 19) ∧
    (TableAtLeast (conditions_of_element 405) 17 ∧ TableAtMost (conditions_of_element 405) 18) ∧
    (TableAtLeast (conditions_of_element 406) 18 ∧ TableAtMost (conditions_of_element 406) 19) ∧
    (TableAtLeast (conditions_of_element 407) 18 ∧ TableAtMost (conditions_of_element 407) 20) ∧
    (TableAtLeast (conditions_of_element 408) 18 ∧ TableAtMost (conditions_of_element 408) 20) ∧
    (TableAtLeast (conditions_of_element 409) 17 ∧ TableAtMost (conditions_of_element 409) 20)

def row_3_exact : Prop :=
    TableExactly (conditions_of_element 410) 15 ∧
    TableExactly (conditions_of_element 411) 17 ∧
    TableExactly (conditions_of_element 412) 18 ∧
    TableExactly (conditions_of_element 413) 17 ∧
    TableExactly (conditions_of_element 414) 17 ∧
    TableExactly (conditions_of_element 415) 18 ∧
    TableExactly (conditions_of_element 416) 17 ∧
    TableExactly (conditions_of_element 417) 18 ∧
    TableExactly (conditions_of_element 419) 18 ∧
    TableExactly (conditions_of_element 424) 18 ∧
    TableExactly (conditions_of_element 427) 17 ∧
    TableExactly (conditions_of_element 428) 17 ∧
    TableExactly (conditions_of_element 430) 18 ∧
    TableExactly (conditions_of_element 431) 18 ∧
    TableExactly (conditions_of_element 432) 17 ∧
    TableExactly (conditions_of_element 433) 18 ∧
    TableExactly (conditions_of_element 434) 18 ∧
    TableExactly (conditions_of_element 437) 18 ∧
    TableExactly (conditions_of_element 440) 18 ∧
    TableExactly (conditions_of_element 442) 18 ∧
    TableExactly (conditions_of_element 449) 18 ∧
    TableExactly (conditions_of_element 453) 19 ∧
    TableExactly (conditions_of_element 459) 18 ∧
    TableExactly (conditions_of_element 461) 19 ∧
    TableExactly (conditions_of_element 462) 18 ∧
    TableExactly (conditions_of_element 466) 18

def row_3_bounds : Prop :=
    (TableAtLeast (conditions_of_element 418) 18 ∧ TableAtMost (conditions_of_element 418) 19) ∧
    (TableAtLeast (conditions_of_element 420) 19 ∧ TableAtMost (conditions_of_element 420) 20) ∧
    (TableAtLeast (conditions_of_element 421) 18 ∧ TableAtMost (conditions_of_element 421) 19) ∧
    (TableAtLeast (conditions_of_element 422) 18 ∧ TableAtMost (conditions_of_element 422) 19) ∧
    (TableAtLeast (conditions_of_element 423) 18 ∧ TableAtMost (conditions_of_element 423) 19) ∧
    (TableAtLeast (conditions_of_element 425) 18 ∧ TableAtMost (conditions_of_element 425) 19) ∧
    (TableAtLeast (conditions_of_element 426) 18 ∧ TableAtMost (conditions_of_element 426) 19) ∧
    (TableAtLeast (conditions_of_element 429) 18 ∧ TableAtMost (conditions_of_element 429) 19) ∧
    (TableAtLeast (conditions_of_element 435) 18 ∧ TableAtMost (conditions_of_element 435) 19) ∧
    (TableAtLeast (conditions_of_element 436) 18 ∧ TableAtMost (conditions_of_element 436) 19) ∧
    (TableAtLeast (conditions_of_element 438) 18 ∧ TableAtMost (conditions_of_element 438) 19) ∧
    (TableAtLeast (conditions_of_element 439) 18 ∧ TableAtMost (conditions_of_element 439) 19) ∧
    (TableAtLeast (conditions_of_element 441) 18 ∧ TableAtMost (conditions_of_element 441) 19) ∧
    (TableAtLeast (conditions_of_element 443) 18 ∧ TableAtMost (conditions_of_element 443) 19) ∧
    (TableAtLeast (conditions_of_element 444) 18 ∧ TableAtMost (conditions_of_element 444) 19) ∧
    (TableAtLeast (conditions_of_element 445) 18 ∧ TableAtMost (conditions_of_element 445) 19) ∧
    (TableAtLeast (conditions_of_element 446) 18 ∧ TableAtMost (conditions_of_element 446) 19) ∧
    (TableAtLeast (conditions_of_element 447) 18 ∧ TableAtMost (conditions_of_element 447) 19) ∧
    (TableAtLeast (conditions_of_element 448) 18 ∧ TableAtMost (conditions_of_element 448) 19) ∧
    (TableAtLeast (conditions_of_element 450) 19 ∧ TableAtMost (conditions_of_element 450) 20) ∧
    (TableAtLeast (conditions_of_element 451) 19 ∧ TableAtMost (conditions_of_element 451) 20) ∧
    (TableAtLeast (conditions_of_element 452) 18 ∧ TableAtMost (conditions_of_element 452) 21) ∧
    (TableAtLeast (conditions_of_element 454) 19 ∧ TableAtMost (conditions_of_element 454) 20) ∧
    (TableAtLeast (conditions_of_element 455) 19 ∧ TableAtMost (conditions_of_element 455) 20) ∧
    (TableAtLeast (conditions_of_element 456) 19 ∧ TableAtMost (conditions_of_element 456) 20) ∧
    (TableAtLeast (conditions_of_element 457) 19 ∧ TableAtMost (conditions_of_element 457) 20) ∧
    (TableAtLeast (conditions_of_element 458) 19 ∧ TableAtMost (conditions_of_element 458) 20) ∧
    (TableAtLeast (conditions_of_element 460) 19 ∧ TableAtMost (conditions_of_element 460) 20) ∧
    (TableAtLeast (conditions_of_element 463) 19 ∧ TableAtMost (conditions_of_element 463) 20) ∧
    (TableAtLeast (conditions_of_element 464) 19 ∧ TableAtMost (conditions_of_element 464) 20) ∧
    (TableAtLeast (conditions_of_element 465) 19 ∧ TableAtMost (conditions_of_element 465) 20) ∧
    (TableAtLeast (conditions_of_element 467) 19 ∧ TableAtMost (conditions_of_element 467) 21) ∧
    (TableAtLeast (conditions_of_element 468) 19 ∧ TableAtMost (conditions_of_element 468) 21) ∧
    (TableAtLeast (conditions_of_element 469) 19 ∧ TableAtMost (conditions_of_element 469) 20) ∧
    (TableAtLeast (conditions_of_element 470) 19 ∧ TableAtMost (conditions_of_element 470) 20) ∧
    (TableAtLeast (conditions_of_element 471) 19 ∧ TableAtMost (conditions_of_element 471) 20) ∧
    (TableAtLeast (conditions_of_element 472) 19 ∧ TableAtMost (conditions_of_element 472) 20) ∧
    (TableAtLeast (conditions_of_element 473) 19 ∧ TableAtMost (conditions_of_element 473) 21) ∧
    (TableAtLeast (conditions_of_element 474) 19 ∧ TableAtMost (conditions_of_element 474) 20) ∧
    (TableAtLeast (conditions_of_element 475) 19 ∧ TableAtMost (conditions_of_element 475) 20) ∧
    (TableAtLeast (conditions_of_element 476) 19 ∧ TableAtMost (conditions_of_element 476) 20) ∧
    (TableAtLeast (conditions_of_element 477) 19 ∧ TableAtMost (conditions_of_element 477) 21)

def row_2_exact : Prop :=
    TableExactly (conditions_of_element 478) 18 ∧
    TableExactly (conditions_of_element 480) 19 ∧
    TableExactly (conditions_of_element 481) 19 ∧
    TableExactly (conditions_of_element 482) 19 ∧
    TableExactly (conditions_of_element 483) 19 ∧
    TableExactly (conditions_of_element 486) 20 ∧
    TableExactly (conditions_of_element 489) 20

def row_2_bounds : Prop :=
    (TableAtLeast (conditions_of_element 479) 19 ∧ TableAtMost (conditions_of_element 479) 20) ∧
    (TableAtLeast (conditions_of_element 484) 20 ∧ TableAtMost (conditions_of_element 484) 21) ∧
    (TableAtLeast (conditions_of_element 485) 20 ∧ TableAtMost (conditions_of_element 485) 21) ∧
    (TableAtLeast (conditions_of_element 487) 20 ∧ TableAtMost (conditions_of_element 487) 21) ∧
    (TableAtLeast (conditions_of_element 488) 20 ∧ TableAtMost (conditions_of_element 488) 21) ∧
    (TableAtLeast (conditions_of_element 490) 20 ∧ TableAtMost (conditions_of_element 490) 21) ∧
    (TableAtLeast (conditions_of_element 491) 20 ∧ TableAtMost (conditions_of_element 491) 21)

def row_1_exact : Prop :=
    TableExactly (conditions_of_element 493) 21 ∧
    TableExactly (conditions_of_element 494) 21

structure Twelve : Prop where
  row_8_exact : Cited.row_8_exact
  row_7_exact : Cited.row_7_exact
  row_6_exact : Cited.row_6_exact
  row_5_exact : Cited.row_5_exact
  row_5_bounds : Cited.row_5_bounds
  row_4_exact : Cited.row_4_exact
  row_4_bounds : Cited.row_4_bounds
  row_3_exact : Cited.row_3_exact
  row_3_bounds : Cited.row_3_bounds
  row_2_exact : Cited.row_2_exact
  row_2_bounds : Cited.row_2_bounds
  row_1_exact : Cited.row_1_exact

/-- The narrower parameter. Only these lower conjuncts are needed. -/
def selected : List (Nat × Nat) := [
  (1,3),
  (2,6),
  (3,9),
  (4,6),
  (5,9),
  (7,9),
  (10,12),
  (11,12),
  (14,12),
  (18,9),
  (20,12),
  (23,12),
  (24,12),
  (25,12),
  (27,12),
  (28,13),
  (29,15),
  (31,15),
  (33,15),
  (35,15),
  (36,14),
  (40,12),
  (41,12),
  (45,15),
  (47,15),
  (50,14),
  (57,15),
  (62,14),
  (63,15),
  (64,16),
  (68,15),
  (70,14),
  (79,15),
  (82,15),
  (83,15),
  (84,15),
  (85,18),
  (88,14),
  (91,14),
  (92,14),
  (96,17),
  (97,17),
  (100,15),
  (101,15),
  (109,15),
  (111,15),
  (113,15),
  (117,15),
  (122,17),
  (123,17),
  (125,17),
  (126,15),
  (127,17),
  (132,17),
  (133,15),
  (137,15),
  (142,15),
  (145,16),
  (146,17),
  (152,16),
  (159,17),
  (160,17),
  (161,17),
  (162,17),
  (164,17),
  (166,17),
  (173,17),
  (175,17),
  (178,17),
  (180,16),
  (181,17),
  (182,16),
  (184,17),
  (185,16),
  (188,16),
  (194,17),
  (195,16),
  (196,17),
  (201,16),
  (206,16),
  (207,17),
  (208,17),
  (209,16),
  (210,17),
  (211,17),
  (212,17),
  (213,17),
  (214,17),
  (216,17),
  (217,17),
  (218,17),
  (221,16),
  (225,17),
  (229,17),
  (230,17),
  (232,16),
  (235,17),
  (236,17),
  (237,17),
  (238,17),
  (240,17),
  (244,17),
  (254,17),
  (269,17),
  (280,17),
  (282,17),
  (283,17),
  (285,18),
  (287,18),
  (289,18),
  (290,18),
  (296,17),
  (301,18),
  (306,18),
  (308,17),
  (309,18),
  (310,18),
  (312,18),
  (314,18),
  (316,18),
  (322,18),
  (334,17),
  (335,17),
  (352,18),
  (353,18),
  (354,18),
  (357,18),
  (358,18),
  (359,18),
  (362,18),
  (366,18),
  (367,18),
  (368,18),
  (372,18),
  (373,18),
  (376,18),
  (381,18),
  (415,18),
  (417,18),
  (429,18),
  (430,18),
  (431,18),
  (432,17),
  (433,18),
  (434,18),
  (454,19),
  (456,19),
  (457,19),
  (458,19),
  (460,19),
  (463,19),
  (464,19),
  (470,19),
  (472,19),
  (474,19),
  (477,19),
  (480,19),
  (484,20),
  (485,20),
  (486,20),
  (487,20),
  (488,20),
  (489,20),
  (490,20),
  (491,20),
  (493,21),
  (494,21)]

def Projected : Prop :=
  ∀ p ∈ selected, SourceBound (conditions_of_element p.1) p.2

inductive AllBounds : List (Nat × Nat) → Prop
  | nil : AllBounds []
  | cons {i n : Nat} {ps : List (Nat × Nat)} :
      TableAtLeast (conditions_of_element i) n → AllBounds ps → AllBounds ((i,n)::ps)

theorem extract_all {ps} (p : AllBounds ps) :
    ∀ k ∈ ps, SourceBound (conditions_of_element k.1) k.2 := by
  induction p with
  | nil => simp
  | cons present _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|ht
    · exact present
    · exact ih _ ht

theorem take_bounds (b : Twelve) : Projected := by
  apply extract_all
  unfold selected
  refine .cons b.row_8_exact.1.2 ?_
  refine .cons b.row_8_exact.2.1.2 ?_
  refine .cons b.row_8_exact.2.2.2 ?_
  refine .cons b.row_7_exact.1.2 ?_
  refine .cons b.row_7_exact.2.1.2 ?_
  refine .cons b.row_7_exact.2.2.2.1.2 ?_
  refine .cons b.row_7_exact.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_7_exact.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_7_exact.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.1.2 ?_
  refine .cons b.row_6_exact.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_6_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  refine .cons b.row_5_exact.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_5_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_4_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_4_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 ?_
  refine .cons b.row_3_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  refine .cons b.row_2_exact.2.1.2 ?_
  refine .cons b.row_2_bounds.2.1.1 ?_
  refine .cons b.row_2_bounds.2.2.1.1 ?_
  refine .cons b.row_2_exact.2.2.2.2.2.1.2 ?_
  refine .cons b.row_2_bounds.2.2.2.1.1 ?_
  refine .cons b.row_2_bounds.2.2.2.2.1.1 ?_
  refine .cons b.row_2_exact.2.2.2.2.2.2.2 ?_
  refine .cons b.row_2_bounds.2.2.2.2.2.1.1 ?_
  refine .cons b.row_2_bounds.2.2.2.2.2.2.1 ?_
  refine .cons b.row_1_exact.1.2 ?_
  refine .cons b.row_1_exact.2.2 ?_
  exact .nil
end Cited
#print axioms Cited.take_bounds
