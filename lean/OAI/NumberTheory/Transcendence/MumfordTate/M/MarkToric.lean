module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkDetector
public import OAI.NumberTheory.Transcendence.Geo.QC.PSpace
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# Toric detector

Compute nonvanishing of the detector of the shell class
on the coordinate boundary of projective space.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Detector

namespace Detector

/-! ## Detectors with linear support -/

variable {P P' D D' : Type}
    [TopologicalSpace P] [TopologicalSpace D]
    [TopologicalSpace P'] [TopologicalSpace D']
    {R : Ring P} {R' : Ring P'} {L M : LineBundle R} {L' : LineBundle R'}
    {f : C(P', P)}

abbrev sheaf (L : LineBundle R) := L.toMod.ab

def mulRight (s : R.Raw) (hs : (L⁻¹ * M).Reg s) : (sheaf L).Hom (sheaf M) :=
  (ModSh.homOfLine s (fun x _ => hs x) : L.toMod.Hom M.toMod).toAbSh

lemma mulRight_apply (s : R.Raw) (hs : (L⁻¹ * M).Reg s) (p : P) (x : R p) :
    (mulRight s hs).app p x = x * s p := rfl

def lineMap (ρ : RingSh.Map (gm f) R R')
    (e : ρ.lineMap L = L') : Along f (sheaf L) (sheaf L') :=
  ⟨fun p => (ρ p).toAddMonoidHom, (ρ.mapLineOfEq e).good⟩

structure Test (L : LineBundle R) where
  s : R.Raw
  reg : L⁻¹.Reg s

namespace Test

def eval (t : Test L) : (sheaf L).Hom R.toAbSh :=
  mulRight (M := 1) t.s (by rw [mul_one]; exact t.reg)

lemma eval_apply (t : Test L) (p : P) (x : R p) :
    t.eval.app p x = x * t.s p := rfl

lemma good {t : Test L} {i : C(D, P)}
    (c : IsClosedEmbedding i) (u : ∀ p ∉ Set.range i, IsUnit (t.s p)) :
    Good i t.eval where
  closed := c
  off p hp := (IsUnit.isUnit_iff_mulRight_bijective (a := t.s p)).mp (u p hp)

lemma square {t : Test L} {t' : Test L'}
    (ρ : RingSh.Map (gm f) R R')
    (e : ρ.lineMap L = L') (eq : ρ.rawMap t.s = t'.s) :
    Square t.eval t'.eval ρ (lineMap ρ e) := by
  intro p (x : R (f p))
  change ρ p (x * t.s (f p)) = ρ p x * t'.s p
  rw [map_mul, ← eq]; rfl

/-- Transport a test to specified section data. -/
def pull (t : Test L) (ρ : RingSh.Map (gm f) R R')
    (e : ρ.lineMap L = L') : Test L' :=
  ⟨ρ.rawMap t.s, by rw [← e, ← map_inv]; exact ρ.reg_lineMap t.reg⟩

lemma factor {t : Test L} {m : Test M} (s : R.Raw) (hs : (L⁻¹ * M).Reg s)
    (eq : t.s = s * m.s) :
    m.eval.comp (mulRight s hs) = t.eval := by
  apply AbSh.Hom.app_injective
  funext p
  refine AddMonoidHom.ext fun (x : R p) => ?_
  change x * s p * m.s p = x * t.s p
  rw [eq, mul_assoc]; rfl

end Test

def scaled (ρ : RingSh.Map (gm f) R R') (u : R'.Rawˣ)
    (e : LineBundle.principal R' u * ρ.lineMap L = L') :
    Along f (sheaf L) (sheaf L') :=
  (mulRight u.val (by rw [← e, mul_comm (LineBundle.principal R' u),
    inv_mul_cancel_left]; exact LineBundle.reg_principal R' u)).comp
    (lineMap ρ (L := L) rfl)

lemma scaled_apply (ρ : RingSh.Map (gm f) R R') (u : R'.Rawˣ)
    (e : LineBundle.principal R' u * ρ.lineMap L = L') (p : P') (x : R (f p)) :
    (scaled ρ u e).app p x = ρ p x * u.val p := rfl

lemma scaled_square {t : Test L} {t' : Test L'}
    (ρ : RingSh.Map (gm f) R R') (u : R'.Rawˣ)
    (e : LineBundle.principal R' u * ρ.lineMap L = L')
    (eq : ρ.rawMap t.s = u.val * t'.s) :
    Square t.eval t'.eval ρ (scaled ρ u e) := by
  intro p (x : R (f p))
  change ρ p (x * t.s (f p)) = ρ p x * u.val p * t'.s p
  rw [map_mul, mul_assoc]
  exact congrArg (ρ p x * ·) (congrFun eq p)

end Detector

namespace Toric

open PSpace Limits

variable (n : ℕ) {r : ℕ}

abbrev space (n : ℕ) : Scheme := Sp ℚ ⨯ PSpace (Fin n)
abbrev line (n : ℕ) : (space n).Line := QC.twistLine ℚ (Fin n)
abbrev neg (n k : ℕ) : (space n).Line := line n ^ (-(k:ℤ))
abbrev coord (n : ℕ) (i : Fin n) : (space n).Raw := relX (Sp ℚ) i

def coordTest (k : ℕ) (i : Fin k → Fin n) : Test (neg n k) where
  s := ∏ j, coord n (i j)
  reg := by
    simpa [neg] using
      LineBundle.reg_prod (I := Finset.univ) (fun j _ => reg_relX (Sp ℚ) (i j))

lemma unit_s (k : ℕ) (i : Fin k → Fin n) (p : space n) :
    IsUnit ((coordTest n k i).s p) ↔ ∀ j, IsUnit (coord n (i j) p) := by
  rw [coordTest]
  change IsUnit ((∏ j, coord n (i j)) p) ↔ _
  rw [Finset.prod_apply]
  simp

abbrev test : Test (neg n n) := coordTest n n id

abbrev cut (n : ℕ) : Test (neg (n+1) n) := coordTest (n+1) n Fin.castSucc

def boundary : Set (space n) := {p | ¬ IsUnit ((test n).s p)}
def inc : C(boundary n, space n) := ⟨_, continuous_subtype_val⟩

lemma mem_boundary (p) :
    p ∈ boundary n ↔ ∃ i, ¬ IsUnit (coord n i p) := by
  rw [boundary, test, Set.mem_ofPred_eq, unit_s, not_forall]
  rfl

lemma closed_inc : IsClosedEmbedding (inc n) := by
  have c := ((space n).unitOpen (test n).s).isOpen.isClosed_compl
  have : IsClosed (boundary n) :=
    Eq.mp (congrArg IsClosed (Set.ext fun _ => not_congr ((test n).reg.mem_unitOpen))) c
  exact this.isClosedEmbedding_subtypeVal

lemma safe : Good (inc n) (test n).eval :=
  Test.good (closed_inc n) fun p hp => not_not.mp fun h => hp ⟨⟨p,h⟩,rfl⟩

lemma safe_cut : Good (inc (n+1)) (cut n).eval :=
  Test.good (closed_inc _) fun p hp =>
    (unit_s ..).mpr fun _ => not_not.mp fun h =>
      hp ⟨⟨p,(mem_boundary _ _).mpr ⟨_,h⟩⟩,rfl⟩

def shell (r : ℕ) : Shell r (boundary (r+2)) where
  face i := {p | ¬ IsUnit (coord _ i p.val)}
  closed i := by
    have c := ((relChart (Sp ℚ) i).isOpen.isClosed_compl).preimage
      (inc (r+2)).continuous
    exact Eq.mp (congrArg IsClosed (Set.ext fun _ => not_congr (isUnit_relX _ _ _).symm)) c
  cover p := (mem_boundary _ _).mp p.2
  separated p := by
    obtain ⟨i, hi⟩ := (generates_relX _ _).exists_isUnit p.val
    exact ⟨i, fun h => h hi⟩

lemma shell_face (p : boundary (r+2)) (i) :
    p ∈ (shell r).face i ↔ ¬ IsUnit (coord _ i p.val) := Iff.rfl

lemma good_front (x) (hx : x ∉ (shell r).front) :
    Function.Bijective ((cut (r+1)).eval.app (inc _ x)) :=
  (IsUnit.isUnit_iff_mulRight_bijective (a := (cut (r+1)).s (inc _ x))).mp
    ((unit_s ..).mpr fun _ =>
    not_not.mp fun h => hx (Set.mem_iUnion.mpr ⟨_,h⟩))

lemma last_reg :
    ((neg (n+1) (n+1))⁻¹ * neg (n+1) n).Reg (coord _ (Fin.last _)) := by
  have : (neg (n+1) (n+1))⁻¹ * neg (n+1) n = line _ := by
    rw [neg, neg, ← zpow_neg, neg_neg, ← zpow_add]
    simp
  rw [this]
  exact reg_relX _ _

abbrev last := mulRight _ (last_reg n)

lemma last_cut :
    (cut n).eval.comp (last n) = (test (n+1)).eval :=
  Test.factor _ _ ((Fin.prod_univ_castSucc _).trans (mul_comm _ _))

private lemma vanishes_aux (n k : ℕ) (d : ℤ) (eq : d = -(k:ℤ))
    (i : ℤ) [QC.PSpaceCohom] (h₀ : d < 0) (hn : -(n:ℤ) < d) :
    Subsingleton ((sheaf (neg n k)).H i) := by
  have e : neg n k = (QC.twistLine ℚ (Fin n)) ^ d := by subst d; rfl
  rw [e]
  exact (QC.twistCohom ℚ (Fin n)).vanish d i (fun _ _ => h₀)
    (fun _ _ => by simpa using hn)

lemma vanishes (r : ℕ) [QC.PSpaceCohom] :
    Subsingleton ((sheaf (neg (r+2) (r+1))).H r) :=
  vanishes_aux _ _ _ rfl _ (by omega) (by omega)

/-! ## Last-face recursion -/

structure Pad where
  f : space n ⟶ space (n+1)
  u : (space n).Rawˣ
  line_eq : (space n).principalLine u * f.lineMap (line (n+1)) = line n
  cast (i : Fin n) : u.val * f.rawMap (coord _ i.castSucc) = coord _ i
  zero : f.rawMap (coord _ (Fin.last n)) = 0

lemma pad : Nonempty (Pad n) := by
  let v : Fin (n+1) → (space n).Raw := Fin.lastCases 0 (coord n)
  have gen : (line n).Generates v := by
    refine ⟨?_, fun p => ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [v, Fin.lastCases_last]
        exact LineBundle.reg_zero _
      | cast i =>
        simp only [v, Fin.lastCases_castSucc]
        exact reg_relX _ _
    · obtain ⟨i, hi⟩ := (generates_relX _ _).exists_isUnit p
      refine ⟨i.castSucc, ?_⟩
      simp only [v, Fin.lastCases_castSucc]
      exact hi
  obtain ⟨⟨g,u⟩,he,hv⟩ := (universal gen).exists
  let f : space n ⟶ space (n+1) := prod.lift prod.fst g
  have raw (i) : u.val * f.rawMap (coord _ i) = v i := by
    rw [coord, rawMap_relX, prod.lift_snd]
    exact hv i
  refine ⟨⟨f,u, ?_, fun i => by rw [raw]; exact Fin.lastCases_castSucc .., ?_⟩⟩
  · rw [line, QC.twistLine, lineMap_relO1, prod.lift_snd]
    exact he
  · apply u.isUnit.mul_left_cancel
    rw [mul_zero, raw]
    exact Fin.lastCases_last ..

namespace Pad

variable {n} (t : Pad n)

/-- Scaling for the new negative power. -/
def scale : (space n).Rawˣ := (t.u ^ n)⁻¹

lemma scaled_line :
    (space n).principalLine t.scale * t.f.lineMap (neg (n+1) n) = neg n n := by
  rw [neg, neg, scale, map_inv, map_pow, map_zpow,
    ← t.line_eq, mul_zpow]
  simp only [zpow_neg, zpow_natCast]

lemma scaled_cut :
    t.f.rawMap (cut n).s =
      @HMul.hMul (space n).Raw (space n).Raw (space n).Raw inferInstance
        t.scale.val (test n).s := by
  rw [scale, Units.eq_inv_mul_iff_mul_eq]
  change ((t.u ^ n).val * t.f.rawMap (∏ i : Fin n, coord _ i.castSucc))
    = ∏ i : Fin n, coord _ i
  rw [map_prod, Units.val_pow_eq_pow_val, show (t.u.val ^ n) = ∏ _i : Fin n, t.u.val by simp,
    ← Finset.prod_mul_distrib]
  simp_rw [t.cast]

def along : Along t.f.cts (sheaf (neg (n+1) n)) (sheaf (neg n n)) :=
  scaled t.f.map𝒪 t.scale t.scaled_line

lemma sq :
    Square (cut n).eval (test n).eval t.f.map𝒪 t.along :=
  scaled_square (t := cut n) (t' := test n) t.f.map𝒪 t.scale t.scaled_line t.scaled_cut

lemma kill (p : space n) (x) :
    t.along.app p ((last n).app _ x) = 0 := by
  have z : t.f.map𝒪 p (coord _ (Fin.last n) (t.f p)) = 0 :=
    congrFun t.zero p
  let r : (space (n+1)).𝒪 (t.f p) := x
  change @HMul.hMul ((space n).Os p) ((space n).Os p) ((space n).Os p) inferInstance
    (t.f.map𝒪 p (@HMul.hMul ((space (n+1)).Os (t.f p)) ((space (n+1)).Os (t.f p))
      ((space (n+1)).Os (t.f p)) inferInstance r (coord _ (Fin.last n) (t.f p))))
    (t.scale.val p) = 0
  rw [map_mul, z, mul_zero, zero_mul]

lemma last_face (p : space n) :
    ¬ IsUnit (coord _ (Fin.last n) (t.f p)) := by
  intro h
  have m : IsUnit (t.f.rawMap (coord _ (Fin.last n)) p) := h.map (t.f.mapOs p)
  rw [t.zero] at m
  exact m.ne_zero rfl

lemma cast_face (p : space n) (i : Fin n)
    (h : ¬ IsUnit (coord _ i p)) :
    ¬ IsUnit (coord _ i.castSucc (t.f p)) := by
  rw [← t.cast i] at h
  exact fun hu => h ((LineBundle.isUnit_apply (R := (space n).𝒪) t.u p).mul (hu.map (t.f.mapOs p)))

def toBoundary : C(space n, boundary (n+1)) :=
  ⟨fun p => ⟨t.f p, (mem_boundary _ _).mpr ⟨_,t.last_face p⟩⟩, t.f.continuous.subtype_mk _⟩

end Pad

namespace Pad

variable (t : Pad (r+1))

lemma front (p : boundary (r+1)) : t.toBoundary p ∈ (shell r).front := by
  obtain ⟨i, hi⟩ := (mem_boundary _ _).mp p.2
  exact Set.mem_iUnion.mpr ⟨i, t.cast_face p i hi⟩

def face : (shell r).Face (inc (r+1)) where
  into := ⟨fun p => ⟨t.toBoundary p, t.last_face p⟩, t.toBoundary.continuous.subtype_mk _⟩
  seam := ⟨fun p => ⟨t.toBoundary p, t.last_face p, t.front p⟩,
    (t.toBoundary.continuous.comp continuous_subtype_val).subtype_mk _⟩
  sq _ := rfl

lemma maps (v : Pad (r+2)) :
    (shell r).Maps (shell (r+1)).smaller v.face.seam :=
  fun i p h => v.cast_face p i h

lemma transfer [QC.PSpaceCohom]
    (h : (safe (r+1)).fraction r t.face.rel ≠ 0) :
    (safe (r+2)).detector (Shell.rise r) (shell r).absZeta ≠ 0 :=
  t.face.transfer (safe (r+2)) (safe (r+1)) (last _) (cut _).eval
    (safe_cut _) good_front (last_cut _) (vanishes _)
    t.f.map𝒪 t.along t.sq t.kill h

end Pad

private lemma basePoint : Nonempty (space 1) := by
  let X := Sp ℚ
  have g : (1 : X.Line).Generates (fun _ : Fin 1 => 1) :=
    ⟨fun _ => LineBundle.reg_one _, fun _ => ⟨0,isUnit_one⟩⟩
  exact ⟨(prod.lift (𝟙 X) g.hom) (Classical.arbitrary X)⟩

theorem detector_ne [QC.PSpaceCohom] (r : ℕ) :
    (safe (r+2)).detector (Shell.rise r) (shell r).absZeta ≠ 0 := by
  induction r with
  | zero =>
    obtain ⟨t⟩ := pad 1
    obtain ⟨p⟩ := basePoint
    exact t.transfer (t.face.base (safe 1) p (one_ne_zero (α := (space 1).Os p)))
  | succ r ih =>
    obtain ⟨t⟩ := pad (r+2)
    exact t.transfer (t.face.step (safe _) (shell r) t.maps ih)

end Toric
end OAI.NumberTheory.Transcendence.MumfordTate.M
