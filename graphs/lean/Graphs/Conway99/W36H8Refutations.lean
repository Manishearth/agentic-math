import Graphs.Conway99.CoreProfileEngine

/-!
# Wave 36 Unconditional `1`-Ray Spectral Refutations of All `10 / 10` New `e = 12` `H₈` Outer Profiles

Formalizes **all `10 / 10` newly discovered unconditional `1`-ray (`yRay = 1`, `M₋`) pure-`ℤ`
spectral refutations** of `e = 12` `8`-vertex core (`H₈`) outer profiles from Wave 36
(`cert_w36_spectral_profile_refutations.json`), completing the `e ∈ {12, 13}` (`≤ 80` profiles)
unconditional `H₈` spectral refutation census alongside `G860Prof3.lean` (`g8[860] pi = 3`):

* `g8[868]` (mask `49656576`): `pi = 25/37, 35/37, 36/37`
* `g8[874]` (mask `63169696`): `pi = 16/51, 25/51`
* `g8[892]` (mask `163093152`): `pi = 11/36`
* `g8[895]` (mask `179512992`): `pi = 10/37`
* `g8[897]` (mask `187897504`): `pi = 10/59, 22/59`
* `g8[903]` (mask `214222500`): `pi = 5/34`

Every theorem uses **zero floating point, zero `native_decide`, zero `#L₂(3) = 0` assumption,
and zero symmetry assumption**, and certifies **both** non-vacuity (`checkValidOuterProfile = true`)
and unconditional impossibility (`¬ HasCoreOuterProfile`) via `conway99_coreProfile_cert_sound`.
-/

open SimpleGraph

namespace Graphs.Conway99

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[868]` (atlas mask `49656576`, `e = 12`) outer profile `pi = 25/37` (`r = 17`, `lhsUb = 1198338 < rhsTot = 1216897`, margin `+18559`). -/
def w36Cert_g8_868_pi25 : CoreProfileCert where
  m := 8
  adjMask := 49656576
  sMasks := [0, 1, 2, 4, 8, 9, 16, 17, 24, 32, 38, 64, 69, 82, 128, 138, 161]
  nAct := [16, 8, 9, 9, 8, 1, 8, 1, 1, 9, 1, 8, 1, 1, 8, 1, 1]
  yDeg := [10010, -25558, 0, -91948, 0, 5133, 0, 5133, 31441, 6376, 0, -23907, -48727, 69290, 6709, 99905, 80213]
  yCn := [
    [0, -29760, 68732, -19675, -19675, -29592, 0, -30616],
    [31595, 0, 127763, 33064, 33064, -117263, -99989, -130605],
    [40896, 9742, 334726, 9534, 0, 132635, -356505, -283354],
    [0, -229749, 96304, 107685, -48563, 94285, 281270, 94407],
    [0, 0, -9361, 2333, -2945, 0, 43597, 0],
    [-40714, -51092, -17879, -5277, -10555, -155220, 0, -168941],
    [0, 9534, 146887, 7610, 2333, -165782, 0, 71079],
    [-40714, -41557, 138368, 0, -5277, -321002, -168941, 0],
    [-73642, -43048, 0, 0, 0, -204984, -26627, 31471],
    [146702, -125982, 0, 0, 165782, -2020, -135166, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [160246, 394122, -156247, -12981, 30616, 161865, 28730, 26845],
    [0, 0, 0, 0, -112650, 0, 0, 0],
    [0, 0, 0, 0, -95574, 0, 0, 0],
    [160246, 290354, 0, 0, -71079, -3917, 0, 0],
    [0, 0, 0, -116656, 0, 0, 0, 0],
    [0, 0, 0, -94703, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [11, 21, 10, 2, 2, 10, 8, 8]
  vC := [-33, 26, 33, 22, 16, 8, 16, 8, -4, 22, -32, 23, -50, -50, 23, -50, -50]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[868]` (atlas mask `49656576`, `e = 12`) outer profile `pi = 35/37` (`r = 17`, `lhsUb = 1925829 < rhsTot = 2097113`, margin `+171284`). -/
def w36Cert_g8_868_pi35 : CoreProfileCert where
  m := 8
  adjMask := 49656576
  sMasks := [0, 1, 2, 4, 6, 8, 16, 26, 32, 37, 64, 66, 68, 81, 128, 137, 162]
  nAct := [16, 9, 8, 8, 1, 9, 9, 1, 9, 1, 7, 1, 1, 1, 8, 1, 1]
  yDeg := [37326, -118818, -437962, 319955, 0, 210643, -92504, 0, 0, 523395, 170499, -96481, 666305, 334989, -93084, 377104, -169259]
  yCn := [
    [0, 336532, -393681, -299785, 0, -93779, -256396, 0],
    [163297, 0, -161404, -35261, 271555, 180443, 0, -13338],
    [626757, 465485, 0, 271813, 270144, 422327, 0, -936157],
    [0, 149262, -311082, -505334, 0, -243309, 0, -247624],
    [301860, -10501, -148471, -196884, 0, 0, 0, 0],
    [0, 0, 0, -192660, -79840, -171459, -914120, 0],
    [0, 307703, -200548, 0, 112896, 134230, -412837, -262080],
    [-198335, -633086, 0, 0, 0, -120126, 0, 0],
    [0, 64111, -49121, 0, 0, 21345, -422649, 0],
    [0, -1197426, 0, -613430, -418723, 0, 0, 0],
    [1339, 309170, -466772, 566691, 370742, 288880, -154698, 620021],
    [192395, 0, -382967, 785395, 278611, 439153, 0, -680028],
    [-444545, -274330, -701291, 0, 0, 0, 0, 0],
    [0, -893468, -711465, 0, 0, 0, 0, 0],
    [286105, 1515082, 47938, -78858, 488880, 135248, -661159, 113906],
    [0, 0, 0, 0, 0, -463800, 0, 0],
    [0, 0, 0, 53156, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [43, 21, 1, 18, 21, 22, 5, 15]
  vC := [-64, 70, 55, 31, 17, 45, 48, -64, 49, -63, 42, -18, -46, -100, 48, -99, -96]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[868]` (atlas mask `49656576`, `e = 12`) outer profile `pi = 36/37` (`r = 15`, `lhsUb = 883784 < rhsTot = 1061012`, margin `+177228`). -/
def w36Cert_g8_868_pi36 : CoreProfileCert where
  m := 8
  adjMask := 49656576
  sMasks := [0, 1, 2, 4, 8, 16, 26, 32, 37, 64, 70, 81, 128, 137, 162]
  nAct := [15, 9, 9, 9, 9, 9, 1, 9, 1, 8, 1, 1, 8, 1, 1]
  yDeg := [14400, 0, 0, 0, 0, 0, 89050, 0, 89050, -25402, 69523, 69523, -25402, 69523, 69523]
  yCn := [
    [-34531, -34531, -26813, -26813, -26813, -26813, 0, 0],
    [7036, 14072, 8677, 8677, 8677, 8677, -108054, -108054],
    [0, 7036, 8677, 8677, 8677, 8677, -93983, -93983],
    [0, 0, 2675, 5350, 5350, 5350, 0, -84605],
    [0, 0, 0, 2675, 5350, 5350, -79255, 0],
    [0, 0, 0, 0, 2675, 5350, 0, -84605],
    [-131164, 0, -106341, 0, 0, -95641, 0, 0],
    [0, 0, 0, 0, 0, 2675, -79255, 0],
    [0, -117092, 0, -100991, -100991, 0, 0, 0],
    [141146, 127074, 30143, 109398, 30143, 109398, 27503, 55006],
    [0, 0, 0, 0, -79255, 0, 0, 0],
    [0, 0, -84605, 0, 0, 0, 0, 0],
    [141146, 127074, 114748, 30143, 114748, 30143, 0, 27503],
    [0, 0, 0, 0, 0, -79255, 0, 0],
    [0, 0, 0, -84605, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [13, 13, 5, 5, 5, 5, 3, 3]
  vC := [-40, 28, 28, 17, 17, 17, -21, 17, -21, 15, -31, -31, 15, -31, -31]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[874]` (atlas mask `63169696`, `e = 12`) outer profile `pi = 16/51` (`r = 18`, `lhsUb = 12065496 < rhsTot = 12735055`, margin `+669559`). -/
def w36Cert_g8_874_pi16 : CoreProfileCert where
  m := 8
  adjMask := 63169696
  sMasks := [0, 1, 2, 3, 4, 5, 8, 9, 16, 32, 33, 52, 64, 68, 81, 106, 128, 129]
  nAct := [17, 5, 9, 1, 8, 1, 9, 1, 9, 8, 1, 1, 8, 1, 1, 1, 8, 2]
  yDeg := [251001, -497493, 0, 275049, -440379, -255510, -257013, 0, 0, 0, 502002, 1889271, -784566, -235971, 1010016, 2873736, 0, 285570]
  yCn := [
    [0, -544086, 0, -312624, -557613, -765027, 0, -308115],
    [558009, 641403, 1030860, 910962, -3573999, 749889, -304776, 525537],
    [0, 85556, 0, 35978, -1871649, -494982, 227196, -418950],
    [0, 0, -378810, -413653, -6536736, -1051668, 0, -725292],
    [0, 550944, 476100, 463626, 556047, 0, -1391040, 68625],
    [0, 258143, 221490, 161415, -3963780, -374166, 0, -137277],
    [0, 407065, 353970, 358137, -1199475, -237357, 0, -173565],
    [0, 0, 0, 0, -5835510, 0, -2379010, -459819],
    [4222044, 2050659, 0, 1651104, 93636, -4716702, 0, -4647150],
    [0, 795087, 634293, 820638, 5030658, 263169, -413712, -519498],
    [0, 0, -57087, 0, 0, 0, -3298104, -1078614],
    [0, 0, -2789487, 0, 0, 0, -7646094, 0],
    [1848825, 868882, 2817270, 1380249, 1110456, 1744623, 1068122, -1592649],
    [0, 0, 0, 129474, 226791, 0, 0, -2596959],
    [0, 0, 0, 0, 0, 0, 0, -8209998],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 452295, 393300, 466830, 4682034, 577980, 2437920, 3249],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [12, -61, -14, -70, -66, -118, -124, 38]
  vC := [167, -82, -98, -6, -63, -2, -106, -20, -102, -171, -4, 272, -178, 5, 234, 500, -19, 76]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[874]` (atlas mask `63169696`, `e = 12`) outer profile `pi = 25/51` (`r = 18`, `lhsUb = 24874758 < rhsTot = 30270330`, margin `+5395572`). -/
def w36Cert_g8_874_pi25 : CoreProfileCert where
  m := 8
  adjMask := 63169696
  sMasks := [0, 1, 2, 3, 4, 8, 9, 16, 20, 32, 37, 48, 64, 68, 81, 106, 128, 129]
  nAct := [17, 6, 9, 1, 8, 9, 1, 8, 1, 8, 1, 1, 8, 1, 1, 1, 8, 2]
  yDeg := [1028196, 3943008, -7441308, 0, -5702922, -7441308, 0, -930852, -3938562, -3090672, 4591782, 0, 1681398, 0, 14135922, -528246, -7453476, 0]
  yCn := [
    [-6510456, 5178060, 3926394, 5178060, -845676, 0, -4772070, 6181920],
    [-3366927, 4422762, 2320056, 4422762, -2452014, -1627614, -6399684, -1099791],
    [0, 7812189, 333072, 7624008, 7780050, 0, 6998616, 7021098],
    [0, 0, -7446978, -376362, 0, -10693998, 0, -5322789],
    [0, 13260600, 5839083, 5813622, 0, 0, -9537786, 5448312],
    [0, 8000370, 7780050, 7812189, -8517960, 15849648, 0, 7021098],
    [0, 0, 0, 0, -16298010, 0, -10693998, -5322789],
    [0, 1041552, 6906096, 17339562, 1067013, -11671812, 0, 676242],
    [0, 3164436, 3740409, 12015468, -3165687, -19129644, -12223548, 0],
    [2319084, 11770686, 9544140, -4078962, 16443882, 4124961, -6636528, 69858],
    [0, 693108, -5832729, 0, 0, 0, 0, -20805021],
    [0, -448362, 5636502, 0, 0, 0, -11978838, -11083140],
    [2319084, 0, 14309856, 6998616, 0, 10114380, 0, -4702212],
    [0, 0, 0, -448362, -6041664, 0, 0, -11083140],
    [0, 0, 0, 0, -15376869, 0, 0, -30349161],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [4792419, 8019846, 7796646, 8019846, 7796646, 10718370, 10718370, 7467876],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [71, 135, 31, 135, 31, 238, 238, -65]
  vC := [-338, 253, 203, 50, 123, 203, 50, 123, -28, 339, -499, -30, 339, -30, -499, -1000, 40, -115]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[892]` (atlas mask `163093152`, `e = 12`) outer profile `pi = 11/36` (`r = 16`, `lhsUb = 780241 < rhsTot = 804411`, margin `+24170`). -/
def w36Cert_g8_892_pi11 : CoreProfileCert where
  m := 8
  adjMask := 163093152
  sMasks := [0, 1, 2, 4, 8, 16, 23, 24, 32, 36, 43, 64, 80, 96, 128, 130]
  nAct := [15, 10, 8, 9, 9, 8, 1, 1, 8, 1, 1, 8, 1, 1, 8, 2]
  yDeg := [13759, -33255, 0, 9207, -45747, 0, 121498, 0, -54954, 0, 11591, 0, 49196, -5758, -48949, 0]
  yCn := [
    [0, -36949, -34930, 20023, -28187, 26766, -20340, 33184],
    [40160, -57450, 500, 0, -26162, 28791, 0, 83625],
    [107134, 9771, 876, 55830, 0, 122353, 0, -18193],
    [32025, 0, -6606, -1572, 0, -9722, 0, -13552],
    [87478, 0, 43314, 48348, -9722, 0, 0, 41402],
    [69638, 12159, -2934, 61742, 3782, 0, -1807, -17398],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [55453, -60545, -10067, 0, 0, -117472, -55203, -73024],
    [69638, -55241, 61742, 106974, 62518, 58736, -64325, 104954],
    [0, -127944, 0, 0, 0, 0, -117721, -5625],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [37916, 5545, -6345, 48608, 5257, 122728, 787, -7935],
    [0, -61354, -64675, 0, 0, 0, 0, -126062],
    [0, -128753, 0, 45232, 0, 0, 0, -3709],
    [0, 68833, 54167, 54167, 67399, 0, 57364, 49022],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [20, 16, 8, 8, 8, 8, 0, -6]
  vC := [-39, 28, 33, 17, 17, 20, -50, -8, 20, -8, -50, 9, -20, -20, 3, -14]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[895]` (atlas mask `179512992`, `e = 12`) outer profile `pi = 10/37` (`r = 17`, `lhsUb = 4088845 < rhsTot = 4315294`, margin `+226449`). -/
def w36Cert_g8_895_pi10 : CoreProfileCert where
  m := 8
  adjMask := 179512992
  sMasks := [0, 1, 2, 4, 8, 15, 16, 24, 32, 40, 51, 64, 66, 96, 128, 129, 144]
  nAct := [15, 9, 9, 10, 8, 1, 8, 1, 8, 1, 1, 8, 1, 1, 8, 1, 1]
  yDeg := [47699, -156593, 0, 0, 163693, 505445, -627892, -286902, -19992, 320998, -266689, -156593, 0, -7674, 0, 0, -458981]
  yCn := [
    [34332, -122260, -87666, -256731, 522929, -84971, 93956, -62637],
    [185731, 214870, 202215, 201248, 0, 241952, 330238, 577269],
    [0, 29138, 202215, 44655, 400884, 0, -30631, 14713],
    [-14384, -170977, 8372, -156597, 432190, -175710, 162851, 6259],
    [-172910, -172910, 11900, 0, 271996, -179311, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [829242, 271766, 219693, 219420, 645079, 261663, 344484, -212992],
    [221149, -179735, 0, 0, 0, -192732, -9700, -410583],
    [-20609, 64750, 219693, 62827, 420595, 37179, -56399, 28959],
    [-628702, -386751, 0, 0, -190392, 0, -410583, -168632],
    [0, 0, 140669, 0, 0, 0, 0, 0],
    [-5376, 198899, 0, 0, 448968, 241952, 157762, 158932],
    [-403673, 0, 0, 0, 0, 0, 0, 0],
    [-446227, 0, 0, 0, 0, 0, 0, 0],
    [-409000, -3037, 0, -156593, 849851, 0, 0, 1170],
    [0, -29871, 0, 0, 0, 0, 0, 0],
    [0, 5080, 0, 0, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [34, 34, 15, 12, 18, 18, -5, -5]
  vC := [-73, 57, 57, 30, 35, -92, 44, -21, 44, -21, -100, 11, -15, -37, 11, -15, -37]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[897]` (atlas mask `187897504`, `e = 12`) outer profile `pi = 10/59` (`r = 16`, `lhsUb = 1021911 < rhsTot = 1041202`, margin `+19291`). -/
def w36Cert_g8_897_pi10 : CoreProfileCert where
  m := 8
  adjMask := 187897504
  sMasks := [0, 1, 2, 4, 8, 12, 16, 23, 32, 43, 48, 64, 66, 128, 129, 192]
  nAct := [15, 9, 9, 9, 9, 1, 8, 1, 8, 1, 2, 8, 1, 8, 1, 1]
  yDeg := [8761, -63572, 0, -29316, 0, 0, -31517, -32010, 0, 28778, 0, 34665, 67822, 33874, 0, 99135]
  yCn := [
    [41220, -22778, 12737, -16691, 14534, -16938, -47986, -46522],
    [68843, 74444, 98951, 69722, 0, 74218, 0, -45948],
    [0, 5607, 35569, 6344, 79904, 0, -109846, 0],
    [0, 0, 31059, 32853, 0, 26479, 0, 0],
    [0, 0, 0, 1794, -2877, 0, 0, 0],
    [-108830, -45759, 0, 0, -73354, -12428, 0, 0],
    [101466, -41809, 64501, 38115, 33446, -4912, 2774, 0],
    [0, 0, 20244, 0, 0, 0, 0, 0],
    [-4304, 6542, 6484, 3701, 40266, 1908, 0, 2690],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [-15577, -84990, 0, 0, 0, 0, 0, 0],
    [32444, 78829, -3315, -32601, -3783, -32537, 0, -68009],
    [-83207, 0, -41102, -70455, 0, -77079, 0, -72703],
    [78660, -30765, -2825, -32116, -534, -34751, 481, 0],
    [0, -2768, 27772, -1566, -71572, 0, 0, 0],
    [0, 0, -75793, -105195, -76675, -108073, 0, 0]
  ]
  yRay := 1
  vH := [15, 15, 6, 6, 4, 4, 0, 0]
  vC := [-31, 24, 25, 14, 14, -9, 15, -40, 15, -40, -11, 8, -10, 7, -6, -24]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[897]` (atlas mask `187897504`, `e = 12`) outer profile `pi = 22/59` (`r = 17`, `lhsUb = 2014688 < rhsTot = 2301921`, margin `+287233`). -/
def w36Cert_g8_897_pi22 : CoreProfileCert where
  m := 8
  adjMask := 187897504
  sMasks := [0, 1, 2, 4, 8, 15, 16, 20, 32, 40, 48, 51, 64, 66, 128, 129, 192]
  nAct := [15, 9, 9, 9, 9, 1, 8, 1, 8, 1, 1, 1, 8, 1, 8, 1, 1]
  yDeg := [42354, -150646, 0, -136716, 80403, 243990, -4298, 0, -221417, 0, -72600, 98667, -150646, 0, 0, 0, 4445]
  yCn := [
    [39637, -111009, 56948, -160171, -81644, 135475, 87300, -63345],
    [178468, 206290, 317686, 100567, 210668, 361032, 0, 88854],
    [0, 27822, 167040, -50079, -6733, 427787, -61791, 0],
    [0, 0, 144979, 72839, 0, -16491, 367765, 150364],
    [0, 0, 0, -72140, 0, -233610, -66755, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [-20396, 46359, 160267, -56852, 15513, 248145, -51655, 15100],
    [-392020, -174619, 0, 0, -180568, -181546, 0, 0],
    [46359, -171042, 393877, 393877, 0, 232632, 382864, 165464],
    [-325265, -392020, 0, 217548, -196081, -414178, 0, 0],
    [-367570, -367570, 215390, 215390, -198896, 49249, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [318305, 229450, -71131, 146270, 217401, 0, 153247, -172280],
    [-70757, 0, -239284, -21883, 0, 0, 0, -349762],
    [78805, 17014, -4376, -71131, 0, 66755, 328127, 2601],
    [0, -15112, -21883, -88638, 0, 0, 0, 0],
    [0, 0, -417109, -49344, 0, -367765, 0, 0]
  ]
  yRay := 1
  vH := [34, 34, 12, 12, 13, 13, -1, -1]
  vC := [-69, 56, 56, 30, 30, -90, 35, -14, 35, -14, -19, -100, 17, -15, 17, -15, -57]

/-- Wave 36 `1`-ray `M₋` spectral refutation certificate for `g8[903]` (atlas mask `214222500`, `e = 12`) outer profile `pi = 5/34` (`r = 18`, `lhsUb = 211651 < rhsTot = 259066`, margin `+47415`). -/
def w36Cert_g8_903_pi5 : CoreProfileCert where
  m := 8
  adjMask := 214222500
  sMasks := [0, 1, 2, 3, 4, 5, 8, 16, 24, 32, 45, 48, 64, 72, 83, 128, 160, 192]
  nAct := [16, 8, 9, 1, 9, 1, 8, 8, 1, 8, 1, 1, 8, 1, 1, 8, 1, 1]
  yDeg := [19923, 0, -79291, 0, -78656, 0, 0, 0, 61675, -41731, 69552, 37687, -42197, 21765, 72473, -31759, -10798, 0]
  yCn := [
    [-53079, 43065, 41879, -35930, -40376, 0, 0, 3366],
    [13795, 418798, 257947, 0, 0, 0, 0, 0],
    [-325941, 82626, 164842, 0, 109763, 153513, 154673, 123668],
    [-440837, 318552, 239732, -103139, 0, 0, 0, 0],
    [-165267, 0, 82220, 102249, 0, 152531, 153683, 122898],
    [-279000, 236821, 158014, 0, -108802, 0, 0, 0],
    [13319, 85840, -16823, 3215, 20983, 200503, -111664, 102308],
    [17019, -22104, 87306, -12767, 5249, 4386, -11954, 0],
    [-66080, -94314, -87507, 0, 0, 78632, -250829, 0],
    [59877, -23569, -22920, -150012, 48538, 47699, 166825, -137841],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [-52028, -228724, -118851, -266096, 0, 0, 0, -261662],
    [60730, -24072, -23410, 162808, 65584, -70708, 48422, 116720],
    [-26557, -99504, -201477, 0, 0, 0, 0, 113947],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [38806, -9153, -8901, -67147, 36106, 215965, -38030, 32659],
    [404, -192203, -191258, -297031, 0, 0, 0, 0],
    [-19379, -208579, -207775, 0, 0, 0, 0, 0]
  ]
  yRay := 1
  vH := [16, 7, 7, 5, 8, 9, 9, 0]
  vC := [-47, 39, 19, -12, 20, -10, 19, 24, -6, 26, -50, -20, 26, -7, -50, 10, -15, -28]

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[868]` outer profile `pi = 25/37`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_868_pi25_refuted :
    w36Cert_g8_868_pi25.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi25 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_868_pi25 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[868]` outer profile `pi = 35/37`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_868_pi35_refuted :
    w36Cert_g8_868_pi35.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi35 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_868_pi35 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[868]` outer profile `pi = 36/37`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_868_pi36_refuted :
    w36Cert_g8_868_pi36.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi36 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_868_pi36 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[874]` outer profile `pi = 16/51`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_874_pi16_refuted :
    w36Cert_g8_874_pi16.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 63169696 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_874_pi16 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_874_pi16 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[874]` outer profile `pi = 25/51`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_874_pi25_refuted :
    w36Cert_g8_874_pi25.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 63169696 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_874_pi25 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_874_pi25 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[892]` outer profile `pi = 11/36`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_892_pi11_refuted :
    w36Cert_g8_892_pi11.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 163093152 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_892_pi11 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_892_pi11 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[895]` outer profile `pi = 10/37`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_895_pi10_refuted :
    w36Cert_g8_895_pi10.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 179512992 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_895_pi10 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_895_pi10 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[897]` outer profile `pi = 10/59`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_897_pi10_refuted :
    w36Cert_g8_897_pi10.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 187897504 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_897_pi10 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_897_pi10 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[897]` outer profile `pi = 22/59`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_897_pi22_refuted :
    w36Cert_g8_897_pi22.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 187897504 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_897_pi22 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_897_pi22 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray spectral refutation of `g8[903]` outer profile `pi = 5/34`:
certifies non-vacuity (`checkValidOuterProfile = true`) AND impossibility in ANY Conway-99 graph. -/
theorem conway99_w36_g8_903_pi5_refuted :
    w36Cert_g8_903_pi5.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 8 214222500 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w36Cert_g8_903_pi5 e :=
  conway99_coreProfile_cert_sound w36Cert_g8_903_pi5 (by decide)

/-- **Master Theorem: All `10 / 10` Wave-36 New `e = 12` `H₈` Outer Profiles Unconditionally Refuted.** -/
theorem conway99_w36_all10_h8_e12_refuted :
    (w36Cert_g8_868_pi25.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi25 e) ∧
    (w36Cert_g8_868_pi35.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi35 e) ∧
    (w36Cert_g8_868_pi36.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 49656576 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_868_pi36 e) ∧
    (w36Cert_g8_874_pi16.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 63169696 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_874_pi16 e) ∧
    (w36Cert_g8_874_pi25.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 63169696 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_874_pi25 e) ∧
    (w36Cert_g8_892_pi11.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 163093152 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_892_pi11 e) ∧
    (w36Cert_g8_895_pi10.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 179512992 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_895_pi10 e) ∧
    (w36Cert_g8_897_pi10.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 187897504 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_897_pi10 e) ∧
    (w36Cert_g8_897_pi22.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 187897504 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_897_pi22 e) ∧
    (w36Cert_g8_903_pi5.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 8 214222500 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w36Cert_g8_903_pi5 e) :=
  ⟨conway99_w36_g8_868_pi25_refuted, conway99_w36_g8_868_pi35_refuted, conway99_w36_g8_868_pi36_refuted, conway99_w36_g8_874_pi16_refuted, conway99_w36_g8_874_pi25_refuted, conway99_w36_g8_892_pi11_refuted, conway99_w36_g8_895_pi10_refuted, conway99_w36_g8_897_pi10_refuted, conway99_w36_g8_897_pi22_refuted, conway99_w36_g8_903_pi5_refuted⟩

end Graphs.Conway99
