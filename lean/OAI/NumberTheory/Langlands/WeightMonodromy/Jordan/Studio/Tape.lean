module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Release
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Airbase

/-!
# Combining normalized representation tapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

open ArithmeticGeometry.Langlands

set_option autoImplicit false


open Away Module _root_.NumberField

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NormedField L]

structure Tape (v : FinPlace F) (j : E →+* L) (X : FRep L (AbsGal F)) (γ : E) where
  K : Type
  [field : NontriviallyNormedField K]
  [localfld : LocalFld K]
  [ultra : IsUltrametricDist K]
  [algebra : Algebra K L]
  rows : Rows (AbsGal F) K
  iso : ((FRep.of rows.act).baseChange L).Iso (X.copies X.dim)
  c : Codec E K
  over : (algebraMap K L).comp c.emb = j
  norm (x) : ‖c.emb x‖ = ‖j x‖
  coeff (g) : algebraMap K L (rows.coeff g) = j γ * X.char g
  u : ℕ → OpenSubgroup (AbsGal F)
  fades : Fades v.p.val u
  close (d g h) : g*h⁻¹ ∈ u d → ‖rows.row g - rows.row h‖ ≤ grain K d

attribute [instance] Tape.field Tape.localfld Tape.ultra Tape.algebra

variable {v : FinPlace F} {j : E →+* L} {X : FRep L (AbsGal F)} {γ : E}

def Credit (j : E →+* L) (X : FRep L (AbsGal F)) (γ : E) (g : AbsGal F) (t : 𝓞 E) : Prop :=
  j t = j γ * X.char g

namespace Tape

variable (T : Tape v j X γ)

open scoped TensorProduct in
theorem card : Fintype.card T.rows.ι = X.dim * X.dim := by
  obtain ⟨e⟩ := T.iso
  have h : finrank L (L ⊗[T.K] (T.rows.ι → T.K)) =
      finrank L (Fin X.dim → X) := e.toLinearEquiv.finrank_eq
  rw [finrank_baseChange, finrank_pi_fintype, finrank_pi_fintype] at h
  simp at h
  exact h

theorem play {g t} (h : Credit j X γ g t) : T.c.emb t = T.rows.coeff g := by
  apply (algebraMap T.K L).injective
  rw [← RingHom.comp_apply,T.over,T.coeff]
  exact h

theorem run (S : Station v E) {M : Type} [AddCommGroup M] [Module L M]
    [FiniteDimensional L M] {A : End L M}
    (pres : Presents X (tiny S.H) (signal S.w) A)
    (pos : 0 < finrank L M) (xd : 0 < X.dim)
    (sub : ∀ d, S.U d ≤ T.u d)
    (ok : ∀ g t, S.tick g t → Credit j X γ g t)
    {d : ℕ} (card : X.dim * X.dim = d) :
    ∃ V : Voice S.script T.K (Fin d), V.c = T.c ∧ Record V X.dim j A := by
  suffices ∃ V : Voice S.script T.K (Fin d), V.c = T.c ∧
      Record V X.dim ((algebraMap T.K L).comp T.c.emb) A from by rwa [T.over] at this
  exact record (S := S.script) X pres pos T.c T.rows _ xd T.iso (by rw [T.card,card,Fintype.card_fin])
    (fun ht ↦ T.play (ok _ _ ht))
    (fun h ↦ T.close _ _ _ (sub _ h)) (stable S.normal _)

end Tape

variable {L' M M' : Type} [NormedField L']
  [AddCommGroup M] [Module L M] [FiniteDimensional L M]
  [AddCommGroup M'] [Module L' M'] [FiniteDimensional L' M']
  {j' : E →+* L'} {Y : FRep L' (AbsGal F)}

theorem broadcast {perm : Permit} (down : Downloads perm) (serve : Service perm)
    (T : Tape v j X γ) (U : Tape v j' Y γ)
    (xd : 0 < X.dim) (dim : X.dim = Y.dim)
    {β C : ℝ} (hb : 0 ≤ β) (hc : 0 ≤ C)
    (sa : Samples β C (fun g t ↦ Credit j X γ g t ∧ Credit j' Y γ g t))
    (ne : ∃ x, ‖j x‖ ≠ ‖j' x‖)
    {A : End L M} {B : End L' M'} {w : LocalWeil v.Comp}
    {H : OpenSubgroup (AbsGal v.Comp)} (normal : H.toSubgroup.Normal)
    (pa : Presents X (tiny H) (signal w) A) (da : 0 < finrank L M)
    (pb : Presents Y (tiny H) (signal w) B) (db : 0 < finrank L' M') :
    Release j j' A B (speed w β) (Wide w) := by
  let S : Station v E :=
    ⟨w,β,hb,H,normal,_,T.fades.inter U.fades,_,C,hc,sa⟩
  obtain ⟨live,two⟩ := serve S
  obtain ⟨V,ev,hv⟩ := T.run S pa da xd (fun _ ↦ inf_le_left) (fun _ _ h ↦ h.1) rfl
  obtain ⟨V',ev',hv'⟩ := U.run S pb db (dim ▸ xd)
    (fun _ ↦ inf_le_right) (fun _ _ h ↦ h.2) (congrArg (fun d ↦ d*d) dim.symm)
  rw [← dim] at hv'
  have : Nonempty (Fin (X.dim * X.dim)) := ⟨⟨0,Nat.mul_pos xd xd⟩⟩
  refine release down xd hv hv' ?_ live two
  obtain ⟨x,h⟩ := ne
  exact ⟨x,by rwa [ev,ev',T.norm,U.norm]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
