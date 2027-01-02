import Graphs.Conway99.CoreProfileEngine

/-!
# Wave 37 First-Ever `e = 14` `J₉` Unconditional Outer-Profile Refutations (`3 / 3`)

Formalizes all **`3 / 3` first-ever `e = 14` `9`-vertex (`J₉`, `90`-vertex outer) unconditional
profile refutations** from Wave 37 (`cert_w37_j9_k10_refutations.json`):

* `g9[5187]` (mask `53240029344`): `pi = 9/11` and `pi = 10/11` (pure pair-edge LP, `yRay = 0`);
* `g9[4927]` (mask `8535761152`): `pi = 111/169` (`1`-ray `M₋` spectral, `yRay = 1`).
-/

open SimpleGraph

namespace Graphs.Conway99

/-- Wave 37 first-ever `e = 14` `J₉` pure pair-edge LP (`yRay = 0`) refutation certificate for `g9[5187]` (atlas mask `53240029344`) outer profile `pi = 9/11` (`r = 20`, `lhsUb = 0 < rhsTot = 30`, margin `+30`). -/
def w37Cert_g9_5187_pi9 : CoreProfileCert where
  m := 9
  adjMask := 53240029344
  sMasks := [0, 1, 2, 4, 6, 8, 11, 13, 16, 19, 21, 24, 32, 33, 64, 65, 128, 129, 256, 257]
  nAct := [10, 2, 8, 8, 1, 8, 1, 1, 8, 1, 1, 1, 8, 2, 8, 2, 8, 2, 8, 2]
  yDeg := [-18, -44, 9, 9, 0, 9, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  yCn := [
    [0, 9, 9, 9, 9, 18, 18, 18, 18],
    [-9, 26, 26, 26, 26, 44, 44, 44, 44],
    [9, -9, -9, -9, -9, -9, -9, -9, -9],
    [9, -9, -9, -9, -9, -9, -9, -9, -9],
    [-9, 9, 9, 0, 0, 0, 0, 0, 0],
    [9, -9, -9, -9, -9, -9, -9, -9, -9],
    [],
    [],
    [9, -9, -9, -9, -9, -9, -9, -9, -9],
    [],
    [],
    [-9, 0, 0, 9, 9, 0, 0, 0, 0],
    [],
    [0, -9, -9, -9, -9, 0, 0, 0, 0],
    [],
    [0, -9, -9, -9, -9, 0, 0, 0, 0],
    [],
    [0, -9, -9, -9, -9, 0, 0, 0, 0],
    [],
    [0, -9, -9, -9, -9, 0, 0, 0, 0]
  ]
  yRay := 0
  vH := []
  vC := []

/-- Wave 37 first-ever `e = 14` `J₉` pure pair-edge LP (`yRay = 0`) refutation certificate for `g9[5187]` (atlas mask `53240029344`) outer profile `pi = 10/11` (`r = 20`, `lhsUb = 4 < rhsTot = 8`, margin `+4`). -/
def w37Cert_g9_5187_pi10 : CoreProfileCert where
  m := 9
  adjMask := 53240029344
  sMasks := [0, 1, 2, 4, 7, 8, 11, 12, 16, 18, 21, 25, 32, 33, 64, 65, 128, 129, 256, 257]
  nAct := [10, 2, 8, 8, 1, 8, 1, 1, 8, 1, 1, 1, 8, 2, 8, 2, 8, 2, 8, 2]
  yDeg := [-2, -4, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  yCn := [
    [0, 1, 1, 1, 1, 2, 2, 2, 2],
    [0, 2, 2, 2, 2, 4, 4, 4, 4],
    [1, -1, -1, -1, -1, -1, -1, -1, -1],
    [1, -1, -1, -1, -1, -1, -1, -1, -1],
    [],
    [1, -1, -1, -1, -1, -1, -1, -1, -1],
    [],
    [0, 1, 0, 0, 1, 0, 0, 0, 0],
    [1, -1, -1, -1, -1, -1, -1, -1, -1],
    [0, 0, 1, 1, 0, 0, 0, 0, 0],
    [],
    [],
    [],
    [0, -1, -1, -1, -1, 0, 0, 0, 0],
    [],
    [0, -1, -1, -1, -1, 0, 0, 0, 0],
    [],
    [0, -1, -1, -1, -1, 0, 0, 0, 0],
    [],
    [0, -1, -1, -1, -1, 0, 0, 0, 0]
  ]
  yRay := 0
  vH := []
  vC := []

/-- Wave 37 first-ever `e = 14` `J₉` `1`-ray `M₋` spectral refutation certificate for `g9[4927]` (atlas mask `8535761152`) outer profile `pi = 111/169` (`r = 22`, `lhsUb = 240430518 < rhsTot = 244639286`, margin `+4208768`). -/
def w37Cert_g9_4927_pi111 : CoreProfileCert where
  m := 9
  adjMask := 8535761152
  sMasks := [0, 1, 2, 3, 4, 8, 16, 32, 41, 50, 64, 65, 76, 80, 81, 128, 133, 161, 256, 257, 258, 264]
  nAct := [10, 6, 8, 1, 9, 8, 8, 8, 1, 1, 7, 1, 1, 1, 1, 8, 1, 1, 6, 1, 1, 1]
  yDeg := [5349969, 13718736, -8958249, 3782088, 0, 0, -9679905, 1294704, 45503406, 21334536, 0, 12795849, 37970208, 1262898, 29102499, -140815098, -96120666, -92702628, 13010193, 37408050, 24293007, 36928926]
  yCn := [
    [-21927573, 0, -10498707, -11983653, 0, -12806505, -7598205, 131260095, -22315392],
    [-13336812, -3796407, -17608482, 42159771, -2881935, -13367088, -13118040, 128219886, -16251840],
    [0, 9566649, 13584915, -47061594, 0, 0, 0, 9129789, 16399917],
    [3051171, -75528, 0, 0, -9022545, -7449633, -10809945, 0, 0],
    [5265414, -2890386, 1238769, -15840171, 0, 0, 0, 83023056, -24928605],
    [-54106083, 58256883, 19032255, 2056356, 49861422, 0, 0, 143422110, -87092802],
    [0, 20098314, 11763441, -37497069, 10556001, 0, 10589697, 90774234, 0],
    [0, 9741465, 1670328, 2525472, 10878705, 479520, 0, 88512282, 31610304],
    [-58954437, 9121797, -36918693, 0, 0, 0, -47766222, 40256712, 0],
    [-18715842, -26622936, -25122150, -138056841, 0, 0, -33966945, 0, 0],
    [0, 9716409, 1081836, 1393848, 0, 0, 236196, 93344634, 0],
    [2980827, 0, -12585303, 48365514, -9100521, -7537113, -10640925, 84137517, 0],
    [-66659625, 0, 0, 0, -18504036, -51085080, 0, 0, 0],
    [1281609, 8027631, -788760, -50513436, 0, -12868875, -1292058, 30163005, 0],
    [-14800788, -21805650, -36738603, -27912258, 0, -44113068, 0, 0, 0],
    [0, 142061598, 59815476, 0, 61422417, 53429688, 48354012, 141641379, 0],
    [0, 79645131, 0, -17226540, 0, 0, 0, 0, 0],
    [-7088562, 89437608, 0, -2300643, 7896123, 0, -2569482, 0, 0],
    [-9420309, -19118061, 13821642, 76534749, -1729728, -43637481, -12179133, 129359295, 0],
    [0, -44348958, -17030313, 104711463, -27127233, -69457914, -37096038, 103990626, 0],
    [-19921320, 0, 0, 0, -37676664, -71159256, -35549064, -28419219, 0],
    [-78687693, 0, 0, 0, 7018848, -76954806, -39999474, 100750122, 0]
  ]
  yRay := 1
  vH := [43, -69, -230, -284, -120, -250, 52, -110, -13]
  vC := [771, -206, -260, -922, -371, -478, -312, -444, 298, 1000, -162, -820, 954, -71, 355, -303, 581, 661, -285, -107, 528, 575]

/-- Unconditional pure-`ℤ` pure pair-edge LP (`yRay = 0`) refutation of `e = 14` `g9[5187]` outer profile `pi = 9/11`. -/
theorem conway99_w37_g9_5187_pi9_refuted :
    w37Cert_g9_5187_pi9.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 9 53240029344 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w37Cert_g9_5187_pi9 e :=
  conway99_coreProfile_cert_sound w37Cert_g9_5187_pi9 (by decide)

/-- Unconditional pure-`ℤ` pure pair-edge LP (`yRay = 0`) refutation of `e = 14` `g9[5187]` outer profile `pi = 10/11`. -/
theorem conway99_w37_g9_5187_pi10_refuted :
    w37Cert_g9_5187_pi10.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 9 53240029344 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w37Cert_g9_5187_pi10 e :=
  conway99_coreProfile_cert_sound w37Cert_g9_5187_pi10 (by decide)

/-- Unconditional pure-`ℤ` `1`-ray `M₋` spectral refutation of `e = 14` `g9[4927]` outer profile `pi = 111/169`. -/
theorem conway99_w37_g9_4927_pi111_refuted :
    w37Cert_g9_4927_pi111.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V}
        (e : maskGraph 9 8535761152 ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H w37Cert_g9_4927_pi111 e :=
  conway99_coreProfile_cert_sound w37Cert_g9_4927_pi111 (by decide)

/-- **All `3 / 3` Wave-37 First-Ever `e = 14` `J₉` Outer Profiles Unconditionally Refuted.** -/
theorem conway99_w37_all3_e14_j9_refuted :
    (w37Cert_g9_5187_pi9.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 9 53240029344 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w37Cert_g9_5187_pi9 e) ∧
    (w37Cert_g9_5187_pi10.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 9 53240029344 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w37Cert_g9_5187_pi10 e) ∧
    (w37Cert_g9_4927_pi111.checkValidOuterProfile = true ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj], IsConway99 G → ∀ {H : Finset V} (e : maskGraph 9 8535761152 ≃g G.induce (H : Set V)), ¬ HasCoreOuterProfile G H w37Cert_g9_4927_pi111 e) :=
  ⟨conway99_w37_g9_5187_pi9_refuted, conway99_w37_g9_5187_pi10_refuted, conway99_w37_g9_4927_pi111_refuted⟩

end Graphs.Conway99
