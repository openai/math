module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.OrchardEstate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Tunnel

/-!
# Importing geometry

A channel allows mixing directions from a source estate into a
target one. Each source model should be pulled onto some target model
compatibly with horizontal classes and vertical fees. The good
channel needn't come from a tunnel (a particular way of obtaining
site compatibility).
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {A : Bunker S} {B : Bunker T}

namespace Estate

variable {σ τ : Type} (E : A.Estate σ) (F : B.Estate τ)

/-- Data for importing width and fee directions from `E` into `F`. -/
structure Channel (E : A.Estate σ) (F : B.Estate τ) where
  w : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)
  site : B.Site → A.Site

namespace Channel
variable {E F} (c : E.Channel F)

def pull : (A.Site → ℝ) →ₗ[ℝ] (B.Site → ℝ) where
  toFun a := fun s => a (c.site s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Covers {i j} (f : (A.M i).Transplant (B.M j)) : Prop extends f.OK where
  width (x) : EPicR.pull f.map (E.L i x) = F.L j (c.w x)
  fee (d) : B.fee j (f.fee d) = c.pull (A.fee i d)

structure Good : Prop where
  wide {x y} : E.wide x → F.wide y → F.wide (y + c.w x)
  credit : E.credit → F.credit
  covers (i) : ∃ j, ∃ f : (A.M i).Transplant (B.M j), c.Covers f

lemma pull_apply (a s) : c.pull a s = a (c.site s) := rfl

lemma monotone : Monotone c.pull := fun _ _ h s => h (c.site s)

variable {c} {i : A.I} {j : B.I} {f : (A.M i).Transplant (B.M j)}

lemma Covers.pull_H (h : c.Covers f) (x d) :
    EPicR.pull f.map (E.H i x d) = F.H j (c.w x) (f.fee d) := by
  rw [H, H, map_sub, h.width, h.cl]

lemma Good.mem (h : c.Good) (p : A.Filtered) {a} (ha : a ∈ A.costs) :
    c.pull a ∈ B.costs := by
  obtain ⟨i,d,rfl⟩ := p.mem_costs.mp ha
  obtain ⟨_, _, g⟩ := h.covers i
  rw [← g.fee]
  exact B.fee_mem _ _

lemma Good.weak (h : c.Good) {x a} (ha : E.weak x a) :
    F.weak (c.w x) (c.pull a) := by
  obtain ⟨i,d,rfl,ha⟩ := ha
  obtain ⟨_, f, g⟩ := h.covers i
  rw [← g.fee]
  apply weak_at
  rw [← g.pull_H]
  exact GD.weak_pull f.map ha

end Channel

def native : E.Channel E := ⟨LinearMap.id, id⟩

lemma Sound.native_good {E : A.Estate σ} (p : E.Sound) : E.native.Good where
  wide hx hy := p.wide_add hy hx
  credit := id
  covers i := ⟨i, Farm.Transplant.id _, Farm.Transplant.ok_id,
    fun _ => EPicR.pull_id _, fun _ => rfl⟩

end Estate

namespace Tunnel.OK

variable {σ τ : Type} {t : A.Tunnel B} (u : t.OK) (p : B.Policy)

def channel (E : A.Estate σ) (F : B.Estate τ)
    (w : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) : E.Channel F :=
  ⟨w, u.site p⟩

lemma channel_good {E : A.Estate σ} {F : B.Estate τ}
    (w : (σ → ℝ) →ₗ[ℝ] (τ → ℝ))
    (width : ∀ i x, EPicR.pull (t.val i).map (E.L i x) = F.L (t.go i) (w x))
    (wide : ∀ ⦃x y⦄, E.wide x → F.wide y → F.wide (y + w x))
    (credit : E.credit → F.credit) :
    (u.channel p E F w).Good where
  wide hx hy := wide hx hy
  credit := credit
  covers i := ⟨_, t.val i, u.ok i, width i, fun _ => rfl⟩

end Tunnel.OK

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
