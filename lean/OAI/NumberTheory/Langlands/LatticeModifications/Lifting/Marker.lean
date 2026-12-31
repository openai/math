module

public import OAI.NumberTheory.Langlands.TensorScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Orbit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Left line stride
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} (v : R.Place) {k : ℝ} {U V T : R.C}

/-- A line-marker map. -/
abbrev Mark (k : ℝ) := Mor (tUnit R.C) (v.line k)

variable {v}

namespace Mark

variable (a : Mark v k)

/-- Advance by a section. -/
def j (U : R.C) : Mor U (v.line k ⊗ₒ U) :=
  (tLUnit U).inv ≫ₐ (a ⊗ₐ aid U)

theorem nat (f : Mor U V) :
    a.j U ≫ₐ (aid _ ⊗ₐ f) = f ≫ₐ a.j V := by
  rw [j,j, ← Mor.seq_assoc f, tLUnit_inv_nat,
    Mor.seq_assoc,Mor.seq_assoc,← tMap_seq, ← tMap_seq]
  simp

theorem slide (U V : R.C) :
    a.j (U ⊗ₒ V) ≫ₐ (tAssoc _ U V).inv = a.j U ⊗ₐ aid V := by
  rw [j,j, Mor.seq_assoc,← tMap_aid U V,tAssoc_inv_nat,
    ← Mor.seq_assoc]
  have e : (tLUnit (U ⊗ₒ V)).inv ≫ₐ (tAssoc _ U V).inv = (tLUnit U).inv ⊗ₐ aid V := by
    have i : (tAssoc (tUnit R.C) U V).trans (tLUnit _) =
        (tLUnit U).tensor (.refl V) := IsoA.ext (tAssoc_tLUnit ..)
    exact congrArg IsoA.inv i
  erw [e,← tMap_seq,Mor.aid_seq]

theorem eqv (v : R.Place) (k : ℝ) : (tLeft (v.line k)).IsEquiv := by
  have h : (v.shift k).IsEquiv := .of_inverse (v.shiftCancel k).symm
    ((v.shiftMulIso (neg_add_cancel k)).trans v.shiftUnitIso)
  exact h.of_iso ⟨fun _ => tBraid .., fun f => tBraid_nat f _⟩

variable [Compatible R]

theorem call (hv : v.weight = 1) (X : R.C) (b k : ℝ) :
    R.call (b+k) (v.line k ⊗ₒ X) = R.call b X := by
  let F := tLeft (v.line k)
  have e (x : Sb X) : R.net (b+k) (F.sub x).obj = R.net b x.obj := by
    rw [← R.net_iso _ ((eqv v k).exact.leftExact.objComp_isIso x).iso]
    exact (Shell.net_twist _ hv _ _).trans (by rw [add_sub_cancel_right])
  apply le_antisymm
  · obtain ⟨x,i⟩ := (eqv v k).sub_surjective (R.trunc (b+k) (F X))
    change R.call _ (F X) ≤ _
    rw [Arith.call,←i,e]
    exact R.net_le_call_of_monic _ x.incl_monic
  · exact (e (R.trunc b X)).ge.trans
      (R.net_le_call_of_monic _ (F.sub _).incl_monic)

@[instance_reducible] def stride (a : Mark v k) (hv : v.weight = 1) : Stride R where
  k := k
  B := tLeft (v.line k)
  exact := R.exact_left _
  rk X := (R.rk_tensor ..).trans (by rw [Shell.rk_line,one_mul])
  deg X := (R.deg_tensor ..).trans (by rw [Shell.rk_line,one_mul,Shell.deg_line hv])
  call b X := call hv X b k
  j := a.j
  nat f := a.nat f
  slide X Y := (tAssoc _ X Y).symm
  slide_nat f Z := tAssoc_inv_nat _ f _
  j_slide := a.slide

theorem rotor (t : R.SlopeTilt) (hv : v.weight = 1) (hk : 0 ≤ k) (h : (a.j T).IsIso) :
    Rotor t (a.stride hv) T := ⟨hk,eqv _ _,h⟩

variable {X : R.G}
open Shell

section
omit [Compatible R]

def gen : Mor (tUnit R.G) (tUnit R.G) :=
  (wrap R.unit).map (line v k) a

theorem map_j (A : Shell X) :
    A.map (A.twist v k) (a.j A.obj) = tScalar a.gen X := by
  let C := (wrap R.unit).tensor A
  have m : A.map C (tLUnit A.obj).inv = (tLUnit X).inv :=
    A.bundle.map_tLUnit_inv
  unfold Shell.twist
  rw [A.map_move_right, j]
  erw [A.map_seq C, m]
  unfold C
  erw [map_tensor, map_aid]
  rw [Mor.seq_assoc]
  rfl

theorem over (w : a.gen = aid _) (A : Shell X) (hk : 0 ≤ k) :
    (Over.twist A v hk).f = a.j A.obj :=
  A.ext (A.twist v k) (by rw [Over.map,map_j,w,tScalar_aid])

end

end Mark

namespace Rotor

variable [Compatible R] {s : Stride R} {t : R.SlopeTilt} (r : Rotor t s T)

theorem return_eq (y : Mor (s.B U) T) : r.roll (s.j U ≫ₐ y) = y := by
  obtain ⟨x,rfl⟩ := r.unroll y
  rw [r.start]

include r

theorem ret_ext {y z : Mor (s.B U) T} (e : s.j U ≫ₐ y = s.j U ≫ₐ z) :
    y = z :=
  (r.return_eq y).symm.trans ((congrArg r.roll e).trans (r.return_eq z))

theorem ret_epi {y : Mor (s.B U) T} (h : y.Epic) : (s.j U ≫ₐ y).Epic := by
  apply r.eqv.faithful.of_map_epic
  rw [← r.roll_seq,r.return_eq]
  exact h.seq r.iso.epic

end Rotor

variable [Compatible R]

theorem safe (t : R.SlopeTilt) (hv : v.weight = 1)
    (m : ∀ d, 0 ≤ d → ∃ a : Mark v d, a.gen = aid _ ∧ (a.j T).IsIso) :
    Safe v T where
  lift A d hd x := by
    obtain ⟨a,w,u⟩ := m d hd
    rw [a.over w]
    exact ⟨_,(a.rotor t hv hd u).start x⟩
  inj A d hd := by
    obtain ⟨a,w,u⟩ := m d hd
    intro x y
    rw [a.over w]
    exact (a.rotor t hv hd u).ret_ext (U := A.obj)
  epi A d hd := by
    obtain ⟨a,w,u⟩ := m d hd
    intro x
    rw [a.over w]
    exact (a.rotor t hv hd u).ret_epi (U := A.obj)

namespace Orbit
variable {X : R.G} {W : Form X} (O : Orbit v W T)
    {A : Shell X} (a : Mark v k) {t : R.SlopeTilt}

theorem roll {hv : v.weight = 1} (w : a.gen = aid _) (r : Rotor t (a.stride hv) T)
    (h : Kin v W A.form) :
    r.roll (O.q A) = O.q (A.twist v k) := by
  apply r.ret_ext
  rw [r.start]
  exact (O.compat h (h.twist k) (a.j A.obj) (by rw [a.map_j,w,tScalar_aid])).symm

theorem rise {hv : v.weight = 1} (w : a.gen = aid _) (r : Rotor t (a.stride hv) T)
    (h : Kin v W A.form)
    {x : Sb A.obj} (hx : SlopeGE 0 x.obj) :
    r.up (spot t (O.q A) x) =
      spot t (O.q (A.twist v k)) ((tLeft (v.line k)).sub x) := by
  rw [r.up_spot _ hx, O.roll a w r h]
  rfl

theorem monomial {hv : v.weight = 1} (w : a.gen = aid _) (r : Rotor t (a.stride hv) T)
    (h : Kin v W A.form)
    (b : Mark v k) {e} (d : b.j T = e ≫ₐ a.j T) :
    b.j A.obj ≫ₐ O.q (A.twist v k) = O.q A ≫ₐ e := by
  erw [← O.roll a w r h]
  exact r.turn e _ ((b.nat _).trans (by rw [d]; rfl))

end Orbit

namespace Mark
variable {X : R.G} {W : Form X} {O : Orbit v W T}
    {g : IsoA X X} {a b : Mark v k} {t : R.SlopeTilt}
    {hv : v.weight = 1} {r : Rotor t (a.stride hv) T}

omit [Compatible R] in
theorem scalar_sends (c : Mor (tUnit R.G) (tUnit R.G)) (u : Sb X) :
    (tScalar c X).Sends u u := by
  rw [Mor.sends_iff_push]
  calc
    _ = (tScalar c X).push (u.incl.push ⊤) := by rw [Mor.push_top,Sb.range_incl]
    _ = u.incl.push ((tScalar c u.obj).push ⊤) := by rw [← Mor.seq_push, ← Mor.seq_push,tScalar_nat]
    _ ≤ u.incl.push ⊤ := u.incl.push_mono le_top
    _ = _ := by rw [Mor.push_top,Sb.range_incl]

def diff (b : Mark v k) (g : IsoA X X) :=
  tScalar b.gen X - g.hom

def relation (a b : Mark v k) (d : Mor U U) :=
  b.j U - d ≫ₐ a.j U

omit [Compatible R] in
theorem map_rel (w : a.gen = aid _) (A : Shell X) {d : Mor A.obj A.obj}
    (m : A.map A d = g.hom) :
    A.map (A.twist v k) (relation a b d) = diff b g := by
  have s (f z) : A.map (A.twist v k) (f-z) =
      A.map _ f - A.map _ z :=
    Bundle.map_sub ..
  rw [relation,s,A.map_seq A,m,a.map_j,b.map_j,w,tScalar_aid,Mor.seq_aid,diff]

theorem lens (w : a.gen = aid _) (safe : Safe v T)
    {e : IsoA T T} (n : b.j T = e.hom ≫ₐ a.j T) (expand : r.Expands e)
    (dry : O.Dry k (diff b g)) :
    Lens O g e r where
  unit := hv
  total := dry.total t hv
  turn := by
    obtain ⟨A,h,i,m,s⟩ := dry
    have u : A.map (A.twist v k) (b.j A.obj - i) = g.hom :=
      (A.bundle.map_sub (A.twist v k).bundle ..).trans (by
        change A.map _ _ - A.map _ _ = _
        rw [b.map_j,m,diff,sub_sub_cancel])
    exact O.acts safe h (h.twist k) u (by
      rw [Mor.sub_seq,O.monomial a w r h b n,s.2.seq_eq_zero, sub_zero])
  expand := expand
  rise h _ hx := O.rise a w r h hx
  kernel {A} h l := by
    obtain ⟨d,m⟩ := l.lift
    have rel := map_rel (b := b) w A m
    refine ⟨_, dry.short hv safe h rel, fun s => ?_⟩
    erw [rel,diff]
    intro x hx
    rw [Mor.sub_apply]
    exact Sb.sub_mem _ (scalar_sends _ _ hx) (dawn_sends l.1 s hx)

theorem expands {e : IsoA T T} (n : b.j T = e.hom ≫ₐ a.j T)
    (ep : (bip.desc a b).Epic) (q : SlopeGE (-k) (bip.desc a b).ker.obj) :
    r.Expands e := by
  apply r.expands_of
  intro U x hx
  change SlopeGE k U at hx
  refine ⟨b.j U, (b.nat x).trans (by rw [n]; rfl), ?_⟩
  let m := bip.desc a b
  let F := (tRight U).seq t.cut
  have h := q.tensor hx
  rw [neg_add_cancel] at h
  obtain ⟨d,l⟩ := R.rightExact_right U m.exact_ker ep
  have y := h.epi ((tRight U).map m.ker.incl).factor_epic
  rw [d.range] at y
  have z : (F.map m).Epic :=
    (t.cut_short ⟨((tRight U).map m).ker.incl_monic, Mor.exact_ker _,l⟩ y).3
  have member (c : Mark v k) : t.shadow (c.j U) = (F.map c).range := by
    rw [AbTilt.shadow,j,t.cut.map_seq]
    exact (t.cut.iso (tLUnit U)).inv_epic.range_seq _
  change t.shadow (a.j U) ⊔ _ = _
  rw [member,member, ← bip.range_desc, ← F.bipIso_desc,
    (F.bipIso _ _).inv_epic.range_seq]
  exact z.range

omit [Compatible R] in
theorem iso {a : Mark v k} (n : a.gen.Monic) (r : R.rk T = 0)
    (z : ∀ U : R.C, IsTorsion U → IsZeroA (U ⊗ₒ T)) :
    (a.j T).IsIso := by
  have i := ((wrap R.unit).mono_iff (Shell.line v k) a).mp n
  have s : ShortExactA a a.range.proj := ⟨i,a.exact_range,a.range.proj_epic⟩
  have l : IsTorsion a.range.quot := by
    have d := R.rk_exact s
    rw [Shell.rk_line, R.rk_unit] at d
    exact R.rk_eq_zero.mp (left_eq_add.mp d)
  have e : (a.j T).Epic :=
    (tLUnit T).inv_epic.seq ((R.rightExact_right T s.2 s.3).1.epic_iff.mpr
      ((z _ l).eq_to _))
  have m := (a.j T).exact_ker
  have q := R.rk_exact ⟨(a.j T).ker.incl_monic,m,e⟩
  rw [R.rk_tensor,r,mul_zero,add_zero] at q
  have := R.rk_eq_zero.mp q.symm
  have d := R.deg_exact ⟨(a.j T).ker.incl_monic,m,e⟩
  rw [R.deg_tensor,r,Shell.rk_line,one_mul,mul_zero,add_zero] at d
  have k := R.deg_eq_zero.mp (right_eq_add.mp d)
  exact (m.monic_iff.mpr (k.eq_from _)).isIso e

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
