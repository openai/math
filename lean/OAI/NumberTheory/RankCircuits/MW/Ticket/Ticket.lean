/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
namespace Book

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj} {T : C.Obj}

structure Ticket (B : Book C) (T : C.Obj) where
  X : C.Obj
  a : B.Label X
  U : X.Sub
  f : X ⟶ₕ T

namespace Ticket

instance : Law (B.Ticket T)
    (((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
      (B.space.prod (C.zoneSpace.prod C.zoneSpace))) :=
  Law.pull (β := Σ X : C.Obj, B.Label X × X.Sub × (X ⟶ₕ T))
    (fun P => ⟨P.X,P.a,P.U,P.f⟩)

instance : AllLegal (B.Ticket T) :=
  ⟨fun P I => ⟨legal_all P.X I, legal_all P.a I, legal_all P.U I, legal_all P.f I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C B) := by
  legal_intro I t ht x hx a ha u hu f hf
  exact ⟨hx,ha,hu,hf⟩


@[legal] theorem legal_X : Legal (@Ticket.X G _ C B) := by
  legal_intro I t ht p hp
  exact hp.1

@[legal] theorem legal_a : Legal (@Ticket.a G _ C B) := by
  legal_intro I t ht p hp
  exact hp.2.1

@[legal] theorem legal_U : Legal (@Ticket.U G _ C B) := by
  legal_intro I t ht p hp
  exact hp.2.2.1

@[legal] theorem legal_f : Legal (@Ticket.f G _ C B) := by
  legal_intro I t ht p hp
  exact hp.2.2.2

variable (P Q R S : B.Ticket T)

instance : Max (B.Ticket T) :=
  ⟨fun P Q => ⟨P.X ×ₕ Q.X, P.a.prod Q.a, P.U.prod Q.U, P.f.copair Q.f⟩⟩

@[legal] theorem legal_sup : Legal (fun (T : C.Obj) (P Q : B.Ticket T) => P ⊔ Q) := by
  change Legal (fun T (P Q : B.Ticket T) => Ticket.mk _ (P.a.prod Q.a) (P.U.prod Q.U) (P.f.copair Q.f))
  legal

def K : P.X.Sub := P.U ⊓ P.f.ker
def H : G.R := P.a.g P.U - P.a.g P.K
def m : G.R := (P ⊔ Q).H - Q.H

@[legal] theorem legal_K : Legal (@K G _ C B) := by unfold K; legal
@[legal] theorem legal_H : Legal (@H G _ C B) := by unfold H; legal
@[legal] theorem legal_m : Legal (@m G _ C B) := by unfold m; legal

theorem k_le : P.K ≤ P.U := inf_le_left
theorem nonneg : 0 ≤ P.H := sub_nonneg.mpr (P.a.mono P.k_le)


@[simp] theorem mem_K {o : Obs G} {x : P.X.El o} : x ∈ₕ P.K ↔ x ∈ₕ P.U ∧ P.f x = 0 := by simp [K]

def KK : (P.X ×ₕ Q.X).Sub := (P ⊔ Q).K

@[simp] theorem mem_KK {o : Obs G} {x : (P.X ×ₕ Q.X).El o} :
    x ∈ₕ P.KK Q ↔ (x.fst ∈ₕ P.U ∧ x.snd ∈ₕ Q.U) ∧ P.f x.fst + Q.f x.snd = 0 := by
  change _ ∈ₕ (P.U.prod Q.U ⊓ (P.f.copair Q.f).ker) ↔ _
  simp

theorem expand :
    P.m Q =ₐ[B.r] P.a.g P.U - ((P.a.prod Q.a).g (P.KK Q) - (P.a.prod Q.a).g
      ((⊥ : P.X.Sub).prod Q.K)) := by
  change (P.a.prod Q.a).g (P.U.prod Q.U) - (P.a.prod Q.a).g (P.KK Q)
    - (Q.a.g Q.U - Q.a.g Q.K) =ₐ[B.r] _
  trop [P.a.g_prod Q.a P.U Q.U,P.a.g_prod Q.a ⊥ Q.K,P.a.g_bot]

/-- A concrete factorization of tickets. -/
def Factor : Prop :=
  ∃ f : P.X ⟶ₕ Q.X, P.a.Arrow Q.a f ∧ ∀ {o : Obs G} {x : P.X.El o},
    x ∈ₕ P.U → f x ∈ₕ Q.U ∧ Q.f (f x) = P.f x


theorem fac_self : P.Factor P := by
  refine ⟨_,P.a.arrow_id,?_⟩
  simp

theorem fac_left : P.Factor (P ⊔ Q) := by
  refine ⟨Hom.inl P.X Q.X,P.a.arrow_inl Q.a,?_⟩
  change ∀ {_ _}, _ → _ ∈ₕ P.U.prod Q.U ∧ P.f.copair Q.f _ = _
  simp

theorem fac_right : Q.Factor (P ⊔ Q) := by
  refine ⟨Hom.inr P.X Q.X,P.a.arrow_inr Q.a,?_⟩
  change ∀ {_ _}, _ → _ ∈ₕ P.U.prod Q.U ∧ P.f.copair Q.f _ = _
  simp

namespace Factor

variable {P Q R}

theorem sup (p : P.Factor R) (q : Q.Factor R) : (P ⊔ Q).Factor R := by
  obtain ⟨f,af,sf⟩ := p
  obtain ⟨g,ag,sg⟩ := q
  refine ⟨f.copair g,af.copair ag,?_⟩
  change ∀ {o} {x : (P.X ×ₕ Q.X).El o}, x ∈ₕ P.U.prod Q.U → _ ∧ _ = P.f.copair Q.f _
  simp only [Sub.mem_prod, Hom.copair_apply, Hom.apply_add]
  rintro o x ⟨i,j⟩
  exact ⟨R.U.add_mem (sf i).1 (sg j).1, congrArg₂ _ (sf i).2 (sg j).2⟩


theorem entropy (p : P.Factor Q) : P.H ≤ₐ[B.r] Q.H := by
  obtain ⟨f,h,s⟩ := p
  apply h.rect Q.k_le
  · intro o y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    exact (s hx).1
  · intro o x hx
    obtain ⟨hx,h⟩ := f.mem_stop.mp hx
    exact (P.mem_K).mpr ⟨hx,(s hx).2.symm.trans ((Q.mem_K).mp h).2⟩

variable (P)

/-- Diminishing returns. Compare kernel cuts along
the product of the identity and the factoring arrow.
The vertical part (bottom times the right kernel) must
be subtracted, thus the two-ended grade. -/
theorem diminish (p : Q.Factor R) : P.m R ≤ₐ[B.r] P.m Q := by
  obtain ⟨f,h,s⟩ := p
  let F := (Hom.id P.X).prod f
  have aF := P.a.arrow_id.prod h
  have i : (⊥ : P.X.Sub).prod R.K ≤ P.KK R := by
    intro o x
    simp
    intro a b c
    simp [a,b,c]
  have j : F.image (P.KK Q) ≤ P.KK R := by
    rw [Hom.image_le]
    intro o x
    simp [F]
    rintro a b c
    refine ⟨⟨a,(s b).1⟩,?_⟩
    rw [(s b).2]
    exact c
  have k : F.stop (P.KK Q) ((⊥ : P.X.Sub).prod R.K) ≤ (⊥ : P.X.Sub).prod Q.K := by
    intro o x
    simp [F]
    intro _ b c d _ _
    exact ⟨d,b,by simpa [d] using c⟩
  trop only [P.expand Q,P.expand R,aF.rect i j k]

end Factor

attribute [trop_unfold] m

theorem m_nn : 0 ≤ₐ[B.r] P.m Q := by trop [(fac_right P Q).entropy]

variable {P Q R} in
theorem Factor.trans (p : P.Factor Q) (q : Q.Factor R) : P.Factor R := by
  obtain ⟨f,af,sf⟩ := p
  obtain ⟨g,ag,sg⟩ := q
  refine ⟨_,ag.comp af,?_⟩
  intro o x hx
  simpa [(sf hx).2] using sg (sf hx).1

theorem triangle : P.m R ≤ₐ[B.r] P.m Q + Q.m R := by
  have l := fac_left P (Q ⊔ R)
  have r := (fac_right Q R).trans (fac_right P _)
  trop [(l.sup r).entropy, (fac_left Q R).diminish P]

variable {P Q} in
theorem Factor.m (p : P.Factor Q) : P.m Q ≤ₐ[B.r] 0 := by
  trop [(p.sup Q.fac_self).entropy]

instance : Preorder (B.Ticket T) where
  le P Q := P.m Q ≤ₐ[B.r] 0
  le_refl P := P.fac_self.m
  le_trans P Q R := by
    trop [P.triangle Q R]

/-! ## Entropy order -/

variable {P Q R S}

theorem le_iff : P ≤ Q ↔ P.m Q ≤ₐ[B.r] 0 := .rfl

theorem Factor.le (p : P.Factor Q) : P ≤ Q := p.m

theorem sub₁ : P ≤ P ⊔ Q := (fac_left ..).le

theorem sub₂ : Q ≤ P ⊔ Q := (fac_right ..).le

theorem diminish (P : B.Ticket T) (h : Q ≤ R) : P.m R ≤ₐ[B.r] P.m Q := by
  trop [le_iff.mp h, P.triangle Q R]

theorem entropy (h : P ≤ Q) : P.H ≤ₐ[B.r] Q.H := by
  trop [le_iff.mp h, (fac_left P Q).entropy]

theorem supLE (p : P ≤ R) (q : Q ≤ R) : P ⊔ Q ≤ R := by
  rw [le_iff]
  have i := fac_left P (Q ⊔ R)
  have j := (fac_left Q R).trans (fac_right P _)
  have k := (fac_right Q R).trans (fac_right P _)
  trop only [le_iff.mp p, le_iff.mp q, (fac_right Q R).diminish P, ((i.sup j).sup k).entropy]

theorem lub (p : P ≤ R) (q : Q ≤ S) : P ⊔ Q ≤ R ⊔ S :=
  supLE (p.trans sub₁) (q.trans sub₂)

theorem diff (h : Q ≤ P) : P.m Q =ₐ[B.r] P.H - Q.H := by
  trop [entropy (supLE le_rfl h), entropy (sub₁ (P := P) (Q := Q))]

theorem reverse (h : P ≤ Q) (k : Q.H ≤ₐ[B.r] P.H) : Q ≤ P := by
  rw [le_iff]
  trop [diff h]

theorem charge (p : P ≤ R ⊔ Q) (s : S ≤ Q) : P.m Q ≤ₐ[B.r] R.m S := by
  trop [entropy (supLE p sub₂), diminish R s]

theorem mono_right (p : P ≤ Q) (R : B.Ticket T) : P.m R ≤ₐ[B.r] Q.m R :=
  charge (p.trans sub₁) le_rfl

theorem chain (P Q R : B.Ticket T) :
    (P ⊔ Q).m R =ₐ[B.r] P.m (Q ⊔ R) + Q.m R := by
  have i : P ⊔ Q ⊔ R ≤ P ⊔ (Q ⊔ R) := supLE
    (supLE sub₁ (sub₁.trans sub₂)) (sub₂.trans sub₂)
  have j : P ⊔ (Q ⊔ R) ≤ P ⊔ Q ⊔ R :=
    supLE (sub₁.trans sub₁) (supLE (sub₂.trans sub₁) sub₂)
  trop [entropy i, entropy j]

theorem split (q : Q ≤ P) (R : B.Ticket T) : P.m (Q ⊔ R) =ₐ[B.r] P.m R - Q.m R := by
  trop [chain P Q R, mono_right (supLE le_rfl q) R, mono_right (sub₁ (P := P) (Q := Q)) R]


end Ticket
end Book
end OAI.NumberTheory.RankCircuits.MW
