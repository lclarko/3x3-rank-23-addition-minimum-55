module
public import Mission53.Cores.Step000
public import Mission53.Cores.Step001
public import Mission53.Cores.Step002
public import Mission53.Cores.Step003
public import Mission53.Cores.Step004
public import Mission53.Cores.Step005
public import Mission53.Cores.Step006
public import Mission53.Cores.Step007
public import Mission53.Cores.Step008
public import Mission53.Cores.Step009
public import Mission53.Cores.Step010
public import Mission53.Cores.Step011
public import Mission53.Cores.Step012
public import Mission53.Cores.Step013
public import Mission53.Cores.Step014
public import Mission53.Cores.Step015
public import Mission53.Cores.Step016
public import Mission53.Cores.Step017
public import Mission53.Cores.Step018
public import Mission53.Cores.Step019
public import Mission53.Cores.Step020
public import Mission53.Cores.Step021
public import Mission53.Cores.Step022
public import Mission53.Cores.Step023
public import Mission53.Cores.Step024
public import Mission53.Cores.Step025
public import Mission53.Cores.Step026
public import Mission53.Cores.Step027
public import Mission53.Cores.Step028
public import Mission53.Cores.Step029
public import Mission53.Cores.Step030
public import Mission53.Cores.Step031
public import Mission53.Cores.Step032
public import Mission53.Cores.Step033
public import Mission53.Cores.Step034
/-! The finite numerical basis, with certified (non-circular) reductions. -/
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 40000

def cited : List Nat := [1, 2, 3, 4, 5, 7, 10, 11, 14, 18, 20, 23, 24, 25, 27, 28, 29, 31, 33, 35, 36, 40, 41, 45, 47, 50, 57, 62, 63, 64, 68, 70, 79, 82, 83, 84, 85, 88, 91, 92, 96, 97, 100, 101, 109, 111, 113, 117, 122, 123, 125, 126, 127, 132, 133, 137, 142, 145, 146, 152, 159, 160, 161, 162, 164, 166, 173, 175, 178, 180, 181, 182, 184, 185, 188, 194, 195, 196, 201, 206, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 221, 225, 229, 230, 232, 235, 236, 237, 238, 240, 244, 254, 269, 280, 282, 283, 285, 287, 289, 290, 296, 301, 306, 308, 309, 310, 312, 314, 316, 321, 322, 334, 335, 352, 353, 354, 357, 358, 359, 362, 366, 367, 368, 372, 373, 376, 381, 415, 417, 429, 430, 431, 432, 433, 434, 454, 456, 457, 458, 460, 463, 464, 470, 472, 474, 477, 480, 484, 485, 486, 487, 488, 489, 490, 491, 493, 494]
def Used : Prop := Assumptions cited

def proofRows := Step000 ++ Step001 ++ Step002 ++ Step003 ++ Step004 ++ Step005 ++ Step006 ++ Step007 ++ Step008 ++ Step009 ++ Step010 ++ Step011 ++ Step012 ++ Step013 ++ Step014 ++ Step015 ++ Step016 ++ Step017 ++ Step018 ++ Step019 ++ Step020 ++ Step021 ++ Step022 ++ Step023 ++ Step024 ++ Step025 ++ Step026 ++ Step027 ++ Step028 ++ Step029 ++ Step030 ++ Step031 ++ Step032 ++ Step033 ++ Step034

theorem row_checks : proofRows.all valid = true := by
  simp only [proofRows, List.all_append, Step000_ok, Step001_ok, Step002_ok, Step003_ok, Step004_ok, Step005_ok, Step006_ok, Step007_ok, Step008_ok, Step009_ok, Step010_ok, Step011_ok, Step012_ok, Step013_ok, Step014_ok, Step015_ok, Step016_ok, Step017_ok, Step018_ok, Step019_ok, Step020_ok, Step021_ok, Step022_ok, Step023_ok, Step024_ok, Step025_ok, Step026_ok, Step027_ok, Step028_ok, Step029_ok, Step030_ok, Step031_ok, Step032_ok, Step033_ok, Step034_ok]
  <;> rfl

theorem accounted : assigned cited proofRows = true := by decide +kernel

theorem count : cited.length = 168 ∧ proofRows.length = 327 := by decide +kernel

theorem original (h : Used) : Inputs :=
  all_rows cited proofRows row_checks accounted h

end Mission53.RR.Reduction
#print axioms Mission53.RR.Reduction.original
