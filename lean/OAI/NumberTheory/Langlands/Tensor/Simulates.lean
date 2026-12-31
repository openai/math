module

public import OAI.NumberTheory.Langlands.Tensor.Cost
public import OAI.NumberTheory.Langlands.Tensor.Blocks

/-! # Matrix simulation using sparse encodings -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β γ δ : Type}

namespace Format

/-- Encoding of format, allowing zero padding. -/
def Encodes (A : Format X α) (B : Format X β) (f : α → β) : Prop :=
  ∀ x a b, B.eqAt x (f a) (f b) ↔ A.eqAt x a b

variable {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
  {f : α → β}

theorem Encodes.id : A.Encodes A id :=
  fun _ _ _ => Iff.rfl

theorem Encodes.trans (h : A.Encodes B f) {g} (k : B.Encodes C g) :
    A.Encodes C (g ∘ f) :=
  fun _ _ _ => (k ..).trans (h ..)

theorem Encodes.prod (h : A.Encodes B f) {g} (k : C.Encodes D g) :
    (A.prod C).Encodes (B.prod D) (Prod.map f g) :=
  fun _ _ _ => and_congr (h ..) (k ..)

theorem Encodes.injective (h : A.Encodes B f) : Function.Injective f :=
  fun _ _ e => A.sep fun x => (h x _ _).mp (e ▸ B.eqAt_refl x _)

theorem Encodes.mk [Zero K] [Finite α] [Finite β] (h : A.Encodes B f) (t : α → K) :
    Test.mk A t = Test.mk B (pad f t) :=
  Test.pad f (Pads.pad t f h)

theorem Encodes.eval [Zero K] [Finite α] [Finite β] (h : A.Encodes B f)
    (p : Price X K) (t : α → K) :
    p.eval A t = p.eval B (pad f t) :=
  congrArg p (h.mk t)

theorem encodes_code [Finite X] (A : Format X α) :
    A.Encodes (.legs id) (A.code id) :=
  A.code_fmt id fun x _ => ⟨x,rfl⟩

theorem On.encodes_code {s} (h : A.On s) :
    A.Encodes (.legs (Subtype.val : s → X)) (A.code Subtype.val) :=
  A.code_fmt _ fun x hx => ⟨⟨x,on_iff.mp h hx⟩,rfl⟩

theorem legs_id_eqAt [Finite X] {α : X → Type} (x) (a b : ∀ x, α x) :
    (legs id).eqAt x a b ↔ a x = b x := by
  simp

end Format

variable [Field K]

/-- `N` simulates `M` using (typically injective) encodings `f`, `g`. -/
structure Simulates (N : Matrix δ γ K) (M : Matrix β α K)
    (f : α → γ) (g : β → δ) : Prop where
  entry : ∀ b a, N (g b) (f a) = M b a
  zero : ∀ d, d ∉ Set.range g → ∀ a, N d (f a) = 0

variable {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
  {f : α → γ} {g : β → δ}
  {M : Matrix β α K} {N : Matrix δ γ K}

theorem Simulates.spectate (h : Simulates N M f g) {ρ σ : Type} (S : Matrix σ ρ K) :
    Simulates (outerM N S) (outerM M S) (Prod.map f id) (Prod.map g id) where
  entry _ _ := congrArg (· * _) (h.entry ..)
  zero d hd a := by
    have : d.1 ∉ Set.range g := fun ⟨b,e⟩ => hd ⟨(b,d.2),Prod.ext e rfl⟩
    change N d.1 (f a.1) * _ = _
    rw [h.zero _ this, zero_mul]

theorem Simulates.onVec_pad [Finite α] [Finite γ] (h : Simulates N M f g)
    (hf : Function.Injective f) (hg : Function.Injective g) (t) :
    onVec N (pad f t) = pad g (onVec M t) := by
  funext d
  calc
    _ = ∑ᶠ a, N d (f a) * t a := by
      symm
      exact finsum_inj f hf (fun _ => by rw [pad_apply hf])
        (fun c hc => by rw [pad_zero _ hc, mul_zero])
    _ = _ := by
      by_cases hd : d ∈ Set.range g
      · obtain ⟨b,rfl⟩ := hd
        simp only [h.entry, pad_apply hg, onVec]
      · simp [pad_zero _ hd, h.zero _ hd]

theorem Simulates.act_pad [Finite α] [Finite γ] (h : Simulates N M f g)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {ρ : Type} [Finite ρ] (t : α × ρ → K) :
    act N (pad (Prod.map f id) t) = pad (Prod.map g id) (act M t) := by
  classical
  rw [← onVec_outer_one, ← onVec_outer_one]
  apply (h.spectate _).onVec_pad
  · exact fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (congrArg (@Prod.snd γ _) e)
  · exact fun _ _ e => Prod.ext (hg (congrArg Prod.fst e)) (congrArg (@Prod.snd δ _) e)

variable [Finite α] [Finite β] [Finite γ] [Finite δ]

theorem TestRel.Acts.simulate {R : TestRel X K} {a} (k : R.Acts C D N a)
    (hf : A.Encodes C f) (hg : B.Encodes D g)
    (h : Simulates N M f g) : R.Acts A B M a := by
  intro ρ _ S t
  rw [(hf.prod .id).mk, (hg.prod .id).mk, ← h.act_pad hf.injective hg.injective]
  exact k S _

theorem Price.CostLE.simulate {p : Price X K} {a} (k : p.CostLE C D N a)
    (hf : A.Encodes C f) (hg : B.Encodes D g)
    (h : Simulates N M f g) : p.CostLE A B M a :=
  k.acts.simulate hf hg h

end OAI.NumberTheory.Langlands.Tensor
