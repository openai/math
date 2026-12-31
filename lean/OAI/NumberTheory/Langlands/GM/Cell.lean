module

public import OAI.NumberTheory.Langlands.GM.Height
public import OAI.NumberTheory.Langlands.GM.CellIFT
public import OAI.NumberTheory.Langlands.GM.LocalZ

/-!
# Big cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


/-- Tangent span for a set of weights. -/
def aisle (r : Weight G → Prop) : Submodule ℂ A :=
  Submodule.span ℂ {X | ∃ α, r α ∧ Ray α X}

def wing (r : Weight G → Prop) : Subgroup Aˣ :=
  Subgroup.closure (uexp '' aisle r)

abbrev UpWing (G : Subgroup Aˣ) := wing (G := G) Pos
abbrev DownWing (G : Subgroup Aˣ) := wing (G := G) (fun α => Pos (-α))

def Cell (G : Subgroup Aˣ) : Set Aˣ :=
  {g | ∃ l ∈ DownWing G, ∃ t : Tor G, ∃ u ∈ UpWing G, l * torPoint t * u = g}

variable {r : Weight G → Prop}

lemma Ray.aisle_mem (hx : Ray α X) (ha : r α) : X ∈ aisle r :=
  Submodule.subset_span ⟨_,ha,hx⟩

lemma aisle_le {V : Submodule ℂ A} (h : ∀ α, r α → ∀ X, Ray α X → X ∈ V) :
    aisle r ≤ V := Submodule.span_le.mpr (by rintro X ⟨α,ha,hx⟩; exact h α ha X hx)

lemma uexp_wing (hx : X ∈ aisle r) : uexp X ∈ wing r :=
  Subgroup.subset_closure ⟨_,hx,rfl⟩

lemma wing_le {V : Subgroup Aˣ} (h : ∀ X ∈ aisle r, uexp X ∈ V) : wing r ≤ V :=
  (Subgroup.closure_le _).mpr (by rintro _ ⟨X,hx,rfl⟩; exact h X hx)

lemma wing_induct (P : Aˣ → Prop) (exp : ∀ X ∈ aisle r, P (uexp X))
    (mul : ∀ a b, P a → P b → P (a*b)) : ∀ g ∈ wing r, P g := by
  intro g hg
  refine Subgroup.closure_induction_left (p := fun g _ => P g) ?_ ?_ ?_ hg
  · simpa using exp 0 (aisle r).zero_mem
  · rintro _ ⟨X,hx,rfl⟩ y _ hy
    exact mul _ _ (exp X hx) hy
  · rintro _ ⟨X,hx,rfl⟩ y _ hy
    rw [← uexp_neg]
    exact mul _ _ (exp _ ((aisle r).neg_mem hx)) hy

namespace HasCut

lemma aisle_tan (h : HasCut G) : aisle r ≤ h.space :=
  aisle_le fun _ _ _ hx => hx.tan

lemma wing_comp (h : HasCut G) : wing r ≤ idComp ℂ G :=
  wing_le fun _ hx => Tangent.exp_comp (h.aisle_tan hx)

lemma tor_comp (h : HasCut G) (t : Tor G) : torPoint t ∈ idComp ℂ G := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  rw [torPoint_exp]
  exact (h.tangent_ht z).exp_comp

lemma cell_comp (h : HasCut G) : Cell G ⊆ (idComp ℂ G : Set Aˣ) := by
  rintro _ ⟨l,hl,t,u,hu,rfl⟩
  exact (idComp ℂ G).mul_mem ((idComp ℂ G).mul_mem (h.wing_comp hl) (h.tor_comp t)) (h.wing_comp hu)

end HasCut

lemma Diadem.cell_dense (hd : Diadem G) (p : Placed G) :
    (idComp ℂ G : Set Aˣ) ⊆ LAG.zClosure ℂ (Cell G) := by
  let h := hd.cut
  let L := aisle (G := G) (fun α => Pos (-α))
  let T := LinearMap.range (dHt (G := G))
  let U := aisle (G := G) Pos
  have ht : T ≤ h.space := by rintro _ ⟨z,rfl⟩; exact h.tangent_ht z
  have hs : h.space ≤ L ⊔ T ⊔ U := by
    intro X hx
    rw [← h.facet_sum hx]
    apply Submodule.sum_mem
    intro α ha
    have r := h.facet_ray hx α
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (h.exists_ht r.tan (r.diag hd)))
    rcases (mem_roots.mp ha').sign hd with hp|hp
    · exact Submodule.mem_sup_right (r.aisle_mem hp)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (r.aisle_mem hp))
  apply p.local_z
  filter_upwards [h.cell_ift h.aisle_tan ht h.aisle_tan hs] with g hg hg'
  obtain ⟨x,hx,_,⟨z,rfl⟩,y,hy,rfl⟩ := hg hg'
  exact ⟨_,uexp_wing hx, expTor z,_,uexp_wing hy,by rw [torPoint_exp]⟩
