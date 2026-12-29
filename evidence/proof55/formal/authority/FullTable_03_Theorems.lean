/-
AUDIT SURFACE

These are the claims this layer makes, and it makes no others.
Read them here and go to FullTable_03_Defs to check the words they are made of say what they appear to say.

Every proof is a bare reference into aux_FullTable_03 or aux_FullTable_03_Table, which are not audited.
The `#print axioms` line under each theorem is the tripwire: the only admissible output is a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import aux_FullTable_03
import aux_FullTable_03_Table

namespace FullTable

/-! ## Exact values for every element of rows 9, 8 and 7 -/

/-- **1.** Row 9, element 0. -/
theorem row_9_exact :
    TableExactly (conditions_of_element 0) 0 :=
  aux_row_9_exact

/-- **2.** Row 8, elements 1 to 3. -/
theorem row_8_exact :
    TableExactly (conditions_of_element 1) 3 ∧
    TableExactly (conditions_of_element 2) 6 ∧
    TableExactly (conditions_of_element 3) 9 :=
  aux_row_8_exact

/-- **3.** Row 7, elements 4 to 17. -/
theorem row_7_exact :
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
    TableExactly (conditions_of_element 17) 14 :=
  aux_row_7_exact

/-! ## Rows 6 to 0 -/

/-- **4.** Row 6, the 68 elements whose exact value is proven. -/
theorem row_6_exact :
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
    TableExactly (conditions_of_element 85) 18 :=
  aux_row_6_exact

/-- **5.** Row 5, the 138 elements whose exact value is proven. -/
theorem row_5_exact :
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
    TableExactly (conditions_of_element 247) 18 :=
  aux_row_5_exact

/-- **6.** Row 5, 24 elements: the best proven lower bound and the best checked upper bound. -/
theorem row_5_bounds :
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
    (TableAtLeast (conditions_of_element 246) 17 ∧ TableAtMost (conditions_of_element 246) 18) :=
  aux_row_5_bounds

/-- **7.** Row 4, the 100 elements whose exact value is proven. -/
theorem row_4_exact :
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
    TableExactly (conditions_of_element 398) 18 :=
  aux_row_4_exact

/-- **8.** Row 4, 62 elements: the best proven lower bound and the best checked upper bound. -/
theorem row_4_bounds :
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
    (TableAtLeast (conditions_of_element 409) 17 ∧ TableAtMost (conditions_of_element 409) 20) :=
  aux_row_4_bounds

/-- **9.** Row 3, the 26 elements whose exact value is proven. -/
theorem row_3_exact :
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
    TableExactly (conditions_of_element 466) 18 :=
  aux_row_3_exact

/-- **10.** Row 3, 42 elements: the best proven lower bound and the best checked upper bound. -/
theorem row_3_bounds :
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
    (TableAtLeast (conditions_of_element 477) 19 ∧ TableAtMost (conditions_of_element 477) 21) :=
  aux_row_3_bounds

/-- **11.** Row 2, the 7 elements whose exact value is proven. -/
theorem row_2_exact :
    TableExactly (conditions_of_element 478) 18 ∧
    TableExactly (conditions_of_element 480) 19 ∧
    TableExactly (conditions_of_element 481) 19 ∧
    TableExactly (conditions_of_element 482) 19 ∧
    TableExactly (conditions_of_element 483) 19 ∧
    TableExactly (conditions_of_element 486) 20 ∧
    TableExactly (conditions_of_element 489) 20 :=
  aux_row_2_exact

/-- **12.** Row 2, 7 elements: the best proven lower bound and the best checked upper bound. -/
theorem row_2_bounds :
    (TableAtLeast (conditions_of_element 479) 19 ∧ TableAtMost (conditions_of_element 479) 20) ∧
    (TableAtLeast (conditions_of_element 484) 20 ∧ TableAtMost (conditions_of_element 484) 21) ∧
    (TableAtLeast (conditions_of_element 485) 20 ∧ TableAtMost (conditions_of_element 485) 21) ∧
    (TableAtLeast (conditions_of_element 487) 20 ∧ TableAtMost (conditions_of_element 487) 21) ∧
    (TableAtLeast (conditions_of_element 488) 20 ∧ TableAtMost (conditions_of_element 488) 21) ∧
    (TableAtLeast (conditions_of_element 490) 20 ∧ TableAtMost (conditions_of_element 490) 21) ∧
    (TableAtLeast (conditions_of_element 491) 20 ∧ TableAtMost (conditions_of_element 491) 21) :=
  aux_row_2_bounds

/-- **13.** Row 1, the 2 elements whose exact value is proven. -/
theorem row_1_exact :
    TableExactly (conditions_of_element 493) 21 ∧
    TableExactly (conditions_of_element 494) 21 :=
  aux_row_1_exact

/-- **14.** Row 1, 1 element: the best proven lower bound and the best checked upper bound. -/
theorem row_1_bounds :
    (TableAtLeast (conditions_of_element 492) 20 ∧ TableAtMost (conditions_of_element 492) 21) :=
  aux_row_1_bounds

/-- **15.** Row 0, 1 element: the best proven lower bound and the best checked upper bound. -/
theorem row_0_bounds :
    (TableAtLeast (conditions_of_element 495) 22 ∧ TableAtMost (conditions_of_element 495) 23) :=
  aux_row_0_bounds

end FullTable

#print axioms FullTable.row_9_exact
#print axioms FullTable.row_8_exact
#print axioms FullTable.row_7_exact
#print axioms FullTable.row_6_exact
#print axioms FullTable.row_5_exact
#print axioms FullTable.row_5_bounds
#print axioms FullTable.row_4_exact
#print axioms FullTable.row_4_bounds
#print axioms FullTable.row_3_exact
#print axioms FullTable.row_3_bounds
#print axioms FullTable.row_2_exact
#print axioms FullTable.row_2_bounds
#print axioms FullTable.row_1_exact
#print axioms FullTable.row_1_bounds
#print axioms FullTable.row_0_bounds
