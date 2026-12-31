module
public import OAI.NumberTheory.Langlands.Period.Classic.Comparison
public import OAI.NumberTheory.Langlands.LocalConditions
public import OAI.NumberTheory.Langlands.FRep.PeriodLift

/-!
# Agreement of Bloch–Kato kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology


open Function

variable {E k G : Type} [Field E] [Field k] [Group G]

section
variable [Algebra k E] {A B : Type}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {σ : Representation k G A} {τ : Representation k G B}

theorem trivialized_eq [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalRing E]
    (X : FRep E G)
    (f : A →ₗ[k] B) (hf : ∀ g x, f (σ g x) = τ g (f x)) (inj : Injective f)
    (covers : ∀ Y : FRep E G, Surjective (induced Y f hf))
    (a : A) (b : B) (ha : ∀ g, σ g a = a) (eq : f a = b) :
    X.trivialized σ a = X.trivialized τ b := by
  have hb (g) : τ g b = b := by rw [← eq, ← hf, ha]
  ext z
  obtain ⟨c, rfl⟩ := X.mkH1_surjective z
  rw [c.mem_trivialized_iff_lift σ ha, c.mem_trivialized_iff_lift τ hb]
  have hi : Injective (PT.map (LinearMap.id : (1 : FRep E G) →ₗ[E] _) f) :=
    PT.map_injective injective_id inj
  have h (w) : PT.map c.proj.toLinearMap LinearMap.id w = PT.tmul k E (1 : E) a ↔
      PT.map c.proj.toLinearMap LinearMap.id (PT.map LinearMap.id f w) =
        PT.tmul k E (1 : E) b := by
    rw [← hi.eq_iff,PT.map_map,PT.map_map]
    have tm : PT.map (LinearMap.id : (1 : FRep E G) →ₗ[E] _) f (PT.tmul k E (1 : E) a) =
        PT.tmul k E (1 : E) b :=
      (PT.map_tmul _ _ (show (1 : FRep E G) from (1 : E)) a).trans (by rw [eq]; rfl)
    rw [tm]; rfl
  constructor
  · rintro ⟨w,hw,g⟩
    exact ⟨_, (induced _ f hf ⟨w,hw⟩).property, (h w).mp g⟩
  · rintro ⟨v,hv,g⟩
    obtain ⟨w,r⟩ := covers _ ⟨v,hv⟩
    have e : PT.map LinearMap.id f w.val = v := congrArg Subtype.val r
    exact ⟨w.val,w.property,(h _).mpr (by rw [e]; exact g)⟩

lemma induced_surjective
    (f : A →ₗ[k] B) (hf : ∀ g x, f (σ g x) = τ g (f x)) (bij : Bijective f)
    (Y : FRep E G) : Surjective (induced Y f hf) := by
  have b : Bijective (PT.map (LinearMap.id : Y →ₗ[E] _) f) :=
    PT.map_bijective bijective_id bij
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := b.surjective y
  have hx : x ∈ Y.periods σ := fun g =>
    b.injective (by rw [← FRep.diag_map_right _ _ (hf g)]; exact hy g)
  exact ⟨⟨x,hx⟩,Subtype.ext rfl⟩

end

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]
variable [Theory] [WittData] [Theta] [PeriodRings] [PeriodRingFacts] [PeriodRealization] [TLaws]

namespace C

open ArithmeticGeometry.Langlands

variable (p)

def fixed : Subalgebra ℚ_[p] (C p) :=
  (F p).equalizer (AlgHom.id _ _)

def actFixed (g : Gp p) : fixed p →ₐ[ℚ_[p]] fixed p :=
  ((act g).comp (fixed p).val).codRestrict _ fun x =>
    show F p (act g x.val) = act g x.val by rw [← act_F, show F p _ = x.val from x.property]

variable {p}

def repFixed (i : G →* Gp p) : Representation ℚ_[p] G (fixed p) :=
  embodied (rep i) (fun g => (actFixed p (i g)).toLinearMap) Subtype.val
    Subtype.val_injective (fun _ _ => rfl)

variable (p)

def compareFixed : Be p →ₐ[ℚ_[p]] fixed p :=
  ((compare p).comp (beSub p).val).codRestrict _ fun x =>
    show F p (compare p x.val) = compare p x.val by rw [F_compare,Be.phi_val x]

variable {p}

lemma equiv_fixed (i : G →* Gp p) (g x) :
    (compareFixed p).toLinearMap (Be.rep i g x) =
      repFixed i g ((compareFixed p).toLinearMap x) :=
  Subtype.ext (act_compare (i g) x.val).symm

variable (p)

theorem fixed_bijective : Bijective (compareFixed p) := by
  constructor
  · intro x y h; exact Subtype.ext (compare_injective p (congrArg Subtype.val h))
  · rintro ⟨x,hx⟩
    change F p x = x at hx
    have r : x ∈ (compare p).range := by
      refine narrow (Submodule.fg_span_singleton x) ?_ x (Submodule.mem_span_singleton_self x)
      intro y hy
      refine ⟨y,hy,?_⟩
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,hx]
    obtain ⟨y,rfl⟩ := r
    refine ⟨⟨y,?_⟩,Subtype.ext rfl⟩
    intro g
    apply compare_injective p
    rw [← F_compare,← act_compare,← act_F]
    exact congrArg (act g) hx

variable {p}

variable [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace G]
  (X : FRep E G) (i : G →* Gp p)

/-- The BK f-condition means trivialization over classical B_cris. -/
theorem condition_f (hi : IsOpen (Set.range i)) (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition i .f ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (rep i) g x - x := by
  rw [FRep.pCondition_f, trivialized_eq X _ (equiv i) (compare_injective p)
    (fun Y => (comparison Y i hi).surjective) 1 1 (fun g => smul_one (i g)) (map_one (compare p))]
  exact X.mkH1_mem_trivialized _ (fun g => map_one (act (i g))) c

/-- The BK e-condition means trivialization over the φ-fixed subring
of classical B_cris. -/
theorem condition_e (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition i .e ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (repFixed i) g x - x := by
  rw [FRep.pCondition_e, trivialized_eq X _ (equiv_fixed i) (fixed_bijective p).injective
    (induced_surjective _ (equiv_fixed i) (fixed_bijective p))
    1 1 (fun g => smul_one (i g)) (map_one (compareFixed p))]
  exact X.mkH1_mem_trivialized _ (fun g => map_one (actFixed p (i g))) c
