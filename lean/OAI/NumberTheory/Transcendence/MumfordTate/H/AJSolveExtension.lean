module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.Baer
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolveBridge
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJCoords

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Matrix Function Groups Arith.Local

variable {K : IntermediateField ℚ ℂ} {P : Pred K} {ℓ : Nat.Primes} {S : Ramification K}
variable {B : Space (GK K)} {b : Type} [DecidableEq b] [Fintype b]
  {Y : Sys K b} (c : Coords B Y)

local notation "𝟙" => RSys.unit K (RI K)

variable (m : IntegralData P ℓ S (RSys.unit K (RI K)) Y)

/-- Extension cofibration unramifiedness property. -/
structure Unram (P : Pred K) (ℓ : Nat.Primes) (S : Ramification K) (Y : Sys K b) : Prop where
  obj : T P ℓ S Y
  ext (x : Extension P 𝟙 Y) : T P ℓ S x.X

/-- Matching relation. -/
def Fits (e : m.E) (y : B.H1) : Prop :=
  ∃ x, m.cls x = e ∧ ∀ p, ∃ d, ContinuousH1.mk (B.et p).ρΛ d = y p ∧
    ∀ σ, x.cochain p σ = c.eCol p (d.val σ)

lemma matched (g : Good P) (hy : P Y) : Matched (Fits c m) := by
  rintro p ι _ e y h a
  choose x hx h using h
  choose d hd h using fun i => h i p
  simp only [← hx, ← hd, ← map_smul, ← map_sum]
  rw [m.criterion, coboundary_iff (g.etale g.unit) (g.etale hy)
      _ _ (fun i => g.etale (x i).mem.1.1),
    ContinuousH1.mk_eq_zero, c.eCol_exists_iff p (fun f => ∀ σ,
      (∑ i, stdEmbInt p.val (a i) • (x i).cochain p σ) = boundary 𝟙 Y f p σ)]
  refine exists_congr fun t => forall_congr' fun σ => ?_
  conv_rhs => rw [← (c.eCol_inj p).eq_iff]
  simp [boundary_apply, h, map_smulₛₗ, c.eCol_act p (g.etale hy)]

lemma unit_TI (g : Good P) : TI P ℓ S 𝟙 := by
  refine ⟨(g.forT ℓ S).unit, ?_⟩
  rintro _ _ ⟨⟩ ⟨⟩
  simp [RSys.unit_rhoAdic]

variable {V : Space (GK K)} {v : Type} [DecidableEq v] [Fintype v]
  {Z : Sys K v} (d : Coords V Z) (i : B.Map V) (u : V.arch.M)

def inclusion : Matrix (v ⊕ Unit) (b ⊕ Unit) ℂ :=
  fromBlocks (c.mat d i) (d.aCol u) 0 1

lemma inclusion_inj : Injective (inclusion c d i u).mulVec := by
  intro x y h
  simp [inclusion, fromBlocks_mulVec] at h
  have r : x ∘ Sum.inr = y ∘ Sum.inr := funext fun _ => congrFun h (.inr _)
  rw [r] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := c.mat_inj d i
    (add_right_cancel (b := d.aCol u *ᵥ y ∘ Sum.inr) (funext fun _ => congrFun h (.inl _)))
  exact funext <| Sum.rec (congrFun l) (congrFun r)

lemma extension_of_lift (g : Good P) (hy : Unram P ℓ S Y) (hz : P Z)
    (y : B.H1) (h : i.Lift u y) :
    ∃ x : Extension (TI P ℓ S) 𝟙 Y, Fits c m (m.cls x) y ∧
      x.X.IsHom (Z.sum 𝟙) (inclusion c d i u) := by
  have eu := g.etale g.unit
  have ey := g.etale hy.obj.1
  have ez := g.etale hz
  choose a ha h using h
  let e : Cochains K b Unit := fun p σ => c.eCol p ((B.et p).q (a p σ))
  let M (p σ) := fromBlocks (Y.rho p σ).val (e p σ) 0 ((𝟙).rho p σ).val
  have rat : IsRationalPoint ℚ (inclusion c d i u) :=
    (c.mat_rational d i).fromBlocks (d.aCol_over _).rational
      isRationalPoint_zero isRationalPoint_one
  have comm (p σ) :
      inclusion c d i u * M p σ = ((Z.sum 𝟙).rho p σ).val * inclusion c d i u := by
    simp [M, e, inclusion, fromBlocks_multiply, c.mat_comm p d i ey ez,
      c.mat_eCol p, ha, ← EtSpace.ρΛ_q, d.eCol_act p ez, d.eCol_toEt]
  obtain ⟨X,hX,inc,hM⟩ := g.as_sub (g.sum hz g.unit) M rat (inclusion_inj ..) comm
  obtain ⟨x,rfl,hxe⟩ := g.extension g.unit hy.obj.1 hX hM
  have z : x.X.ZFrame := by
    rw [x.zFrame_iff (g.etale hX) eu ey (unit_TI (ℓ := ℓ) (S := S) g).2
        (c.zFrame ey), hxe]
    exact fun p σ => c.eCol_over p _
  refine ⟨⟨x.X, ⟨hy.ext x,z⟩, x.left, x.right⟩, ⟨_,rfl,fun p => ?_⟩, inc⟩
  obtain ⟨_,eh⟩ := h p
  exact ⟨_,eh,fun σ => congrFun (congrFun hxe p) σ⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
