module

public import OAI.NumberTheory.Langlands.Nightfall.Dawn
public import OAI.NumberTheory.Langlands.SemTransport
public import OAI.NumberTheory.Langlands.TensorOp

import OAI.NumberTheory.Langlands.DepthOp
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Transporting prefix product along an anti-equivalence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Token
variable {C D : Ac} [Abel C] [Abel D] {F : AF C D} {x y z : F.Token}
variable {f : Mor x.left y.left} {g : Mor y.left z.left}
  {f' : Mor x.right y.right} {g' : Mor y.right z.right}

theorem Rel.of_exact (h : Rel x y f f') (k : Rel y z g g')
    (hf : F.Faithful) (e : ExactA f' g') : ExactA f g :=
  hf.of_map_exact (e.of_iso x.via y.via z.via h.symm k.symm)

theorem Rel.of_monic (h : Rel x y f f') (hf : F.Faithful) (e : f'.Monic) : f.Monic :=
  hf.of_map_monic (e.of_iso x.via y.via h.symm)
end AF.Token

namespace Nightfall

variable {C D : Ac}
variable [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [Abel D] [TauDepth D] [Measured D] [LocalCore D]

/-- An anti-equivalence preserving the depth action, with mates for evaluations. -/
structure Reflection (r : AF C D.op) extends r.IsEquiv where
  tau_rel (X : C) (t : ℝ) : r.map (tau t X) = (tau t (r X).unop).op
  mates (e : Eval C) : ∃ v : Eval D, ∀ X, evlen e X = evlen v (r X).unop

namespace Reflection

open CategoryTheory.Langlands

variable {r : AF C D.op} (a : Reflection r)

include a in
theorem rel_tau (x : r.Token) (t : ℝ) : x.Rel x (tau t _) (tau t x.right.unop).op := by
  unfold AF.Token.Rel
  rw [a.tau_rel]
  exact congrArg Mor.op (tau_nat t x.via.hom.unop)

include a in
theorem profiles {e : Eval C} {v : Eval D}
    (h : ∀ X, evlen e X = evlen v (r X).unop) (x : r.Token) :
    (evlen e).profile x.left = (evlen v).profile x.right.unop := by
  rw [← Length.profile_op (evlen v)]
  let ℓ := (evlen v).op
  change _ = ℓ.profile x.right
  have l : ∀ X, evlen e X = ℓ (r X) := h
  rw [show ℓ.profile x.right = ℓ.profile (r x.left) from
    funext fun t => ℓ.profile_iso x.via t]
  suffices g : (evlen e).h x.left = ℓ.h (r x.left) by
    unfold Length.profile
    rw [g]
  funext t
  let f := tau t x.left
  obtain ⟨c,p⟩ := a.toIsEquiv.exact.rightExact f.exact_range f.range.proj_epic
  have b := ℓ.rk_add c
  have rt : r.map f = tau t (r x.left) := a.tau_rel _ _
  rw [ℓ.rk_epic p, rt, Length.rk, tau_range,ℓ.sb_D,← l f.range.quot] at b
  rw [Length.h,Depths.T, ← tau_range]
  change (evlen e) f.range.quot = _
  linarith


variable [SemTensor D] [TailTensor D]

abbrev basis : SemTransport r := SemTransport.ofEquiv a.toIsEquiv

@[instance_reducible] def star : StarTensor C where
  alt := a.basis.tensor

abbrev times (x y : r.Token) := a.basis.times x y

open AF.Token

variable [SemTensor C] [TailTensor C]

/-- A reflected unit. -/
structure Moon (r : AF C D.op) where
  iso (d : ℝ) : IsoA (win d (winUnit D)).op (r (win d (winUnit C)))
  lift {d e : ℝ} (h : d ≤ e) :
    (iso d).hom ≫ₐ r.map (up _ h) = (down _ h).op ≫ₐ (iso e).hom

variable (m : Moon r)

def Moon.token (d : ℝ) : r.Token := ⟨_,_,m.iso d⟩

def pref (d : ℝ) (X : C) : Mor (a.basis.obj X (win d (winUnit C))) X :=
  (a.times (r.token X) (m.token d)).read (r.token X) a.full
    (winTail d (r X).unop).op

theorem rel_pref_ident (d : ℝ) (X : C) :
    Rel (a.times (r.token X) (m.token d)) (r.token X)
      (a.pref m d X) (winTail d _).op :=
  rel_read ..

set_option backward.isDefEq.respectTransparency.types false in
/-- The same pref matches winTail on arbitrary tokens. -/
theorem rel_pref (d : ℝ) (x : r.Token) :
    Rel (a.times x (m.token d)) x (a.pref m d x.left) (winTail d _).op := by
  have i : Rel x (r.token x.left) (aid _) x.via.hom := by
    simp [AF.Token.Rel, AF.token]
  have j : Rel (r.token x.left) x (aid _) x.via.inv := by
    simp [AF.Token.Rel, AF.token]
  have h := (a.basis.rel_map i (refl _)).seq ((a.rel_pref_ident m d x.left).seq j)
  have k : a.basis.map (aid x.left) (aid (win d (winUnit C))) = aid _ :=
    a.basis.tensor.tMap_aid ..
  erw [k, Mor.aid_seq, Mor.seq_aid] at h
  convert h using 1
  have z :
      winTail d x.right.unop =
        (x.via.inv.unop ≫ₐ winTail d _) ≫ₐ x.via.hom.unop ▷ₐ win d (winUnit D) := by
    rw [Mor.seq_assoc,← winTail_nat, ← Mor.seq_assoc,
      show x.via.inv.unop ≫ₐ x.via.hom.unop = aid _
        from congrArg Mor.unop x.via.hom_inv,
      Mor.aid_seq]
  exact congrArg Mor.op z


@[no_expose] def glow : letI := a.star; Prefix C :=
  letI := a.star
  { leftExact := by
      intro X Y Z W f g h hf
      let x := r.token X
      have l := a.basis.rel_map (refl x) (r.related f)
      have k := a.basis.rel_map (refl x) (r.related g)
      obtain ⟨i,j⟩ := a.toIsEquiv.exact.leftExact h hf
      obtain ⟨i',j'⟩ := TailTensor.rightExact (r X).unop
        (ExactA.unop_iff.mpr i) ((Mor.epic_unop _).mpr j)
      exact ⟨l.of_exact k a.faithful (ExactA.unop_iff.mp i'),
        l.of_monic a.faithful ((Mor.epic_unop _).mp j')⟩
    tau_star := fun t X Y =>
      (a.rel_tau _ t).eq (a.basis.rel_map (refl (r.token X)) (a.rel_tau (r.token Y) t))
        a.faithful (congrArg Mor.op (tau_tensor ..))
    profile_star := by
      intro e X Y t
      obtain ⟨v,h⟩ := a.mates e
      let x := r.token X
      let y := r.token Y
      change (evlen e).profile (a.times x y).left t =
        (evlen e).profile x.left t * (evlen e).profile y.left t
      simp only [a.profiles h]
      exact profile_tensor ..
    pref := a.pref m
    pref_mono := fun d X =>
      (a.rel_pref_ident m d X).of_monic a.faithful
        ((Mor.monic_op _).mpr (winTail_epi _ _))
    pref_exact := fun d X =>
      (a.rel_pref_ident m d X).of_exact (a.rel_tau _ _) a.faithful
        (ExactA.op_iff.mpr (winTail_exact _ _))
    pref_nat := fun d {X Y} f =>
      ((a.rel_pref_ident m d X).seq (r.related f)).eq
        ((a.basis.rel_map (r.related f) (refl _)).seq (a.rel_pref_ident m d Y))
        a.faithful (congrArg Mor.op (winTail_nat d (r.map f).unop))
    up_pref := fun {d e} h X => by
      have l : Rel (m.token d) (m.token e) (up _ h) (down _ h).op := m.lift _
      exact ((a.basis.rel_map (refl (r.token X)) l).seq (a.rel_pref_ident ..)).eq
        (a.rel_pref_ident ..) a.faithful (congrArg Mor.op (winTail_down ..))
    pref_triangle := fun d X Y => by
      refine (a.basis.rel_map (a.rel_pref_ident m d X) (refl (r.token Y))).eq
        ((a.basis.rel_assoc ..).seq
          (a.basis.rel_map (refl _) ((a.basis.rel_braid ..).seq (a.rel_pref_ident ..))))
        a.faithful ?_
      let Y' := (r Y).unop
      let X' := (r X).unop
      have h : winTail d X' ▷ₐ Y' =
          X' ◁ₐ (winTail d Y' ≫ₐ (tBraid _ Y').inv) ≫ₐ
            (tAssoc _ _ _).inv := by
        have e : (tBraid (win d (winUnit D)) Y').inv = (tBraid _ _).hom := by
          apply (tBraid _ _).hom_isIso.cancel_left.mp
          rw [IsoA.hom_inv,tSymmetry]
        rw [e,
          ← winTail_triangle]
        simp
      exact congrArg Mor.op h }

theorem glow_pref (d : ℝ) (X : C) :
    letI := a.star; (a.glow m).pref d X = a.pref m d X := by rfl

omit [SemTensor C] [SemTensor D] [TailTensor C] [TailTensor D]
include a

theorem killed {x : r.Token} {d : ℝ} (h : Depths.Killed d x.left) :
    Depths.Killed d x.right.unop := by
  have l := a.rel_tau x d
  unfold AF.Token.Rel at l
  rw [killed_iff_tau.mp h,AF.map_zero,Mor.seq_zero] at l
  have w : (tau d x.right.unop).op = 0 :=
    x.via.hom_isIso.cancel_right.mp (by erw [← l, Mor.zero_seq]; rfl)
  exact killed_iff_tau.mpr (congrArg Mor.unop w)

/-- Read a cover on the other side as an embedding. -/
theorem canRead (x y : r.Token) (f : Mor y.right.unop x.right.unop) (hf : f.Epic) :
    ∃ i : Mor x.left y.left, i.Monic :=
  ⟨_,(rel_read x y a.full f.op).of_monic a.faithful ((Mor.monic_op _).mpr hf)⟩

end Reflection
end Nightfall
end OAI.NumberTheory.Langlands
