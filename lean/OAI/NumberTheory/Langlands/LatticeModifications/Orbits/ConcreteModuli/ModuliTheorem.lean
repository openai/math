module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli.ModuliAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo
import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Stabilize
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsCharge
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Gap

/-!
# Supplements to the orbit dictionary

* Moduli `bridge`. Last ingredient: pulling back the one-step space
  gives the Grassmannian tower.
* `charge`: slope sum.
* `basic`: testing closed locus at geometric points.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli

open Langlands
open Langlands.AG Space Langlands.Witt uAtlas Gauge _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}

variable (p) (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

lemma empty : Nonempty (paths p k ([] : List (Step n E)) ≅ Space.pt k) := by
  have := (pb.isPullback (chain.src p k []) (latSpace.stdHom p k n E)).isIso_snd_of_isIso
  exact ⟨asIso (pb.snd ..)⟩

variable (w : List (Step n E)) (s : Step n E)

def proj : paths p k w ⟶ chain p k w := pb.fst ..

def drop : paths p k (w ++ [s]) ⟶ paths p k w :=
  pb.lift (proj p k _ ≫ chain.left p k w [s]) (pb.snd ..)
    (by rw [Category.assoc, chain.left_src]; exact pb.condition ..)

lemma pull_drop :
    IsPullback (proj p k _ ≫ chain.right p k w [s]) (drop p k w s)
      (chain.src ..) (proj p k w ≫ chain.tgt ..) :=
  IsPullback.paste_horiz
    (IsPullback.of_bot (by exact pb.isPullback (chain.src p k (w ++ [s])) _)
      (by rfl) (pb.isPullback (chain.src p k w) _))
    (chain.isPullback ..).flip

lemma drop_L {A : CommAlgCat.{0} k} [PerfectRing A p]
    (y : paths p k (w ++ [s]) A) (i) (h : i ≤ w.length) :
    (path ((drop p k w s).app y)).L i = (path y).L i := by
  funext e
  apply Submodule.map_injective_of_injective emb_inj
  rw [← vertex_sub, ← vertex_sub]
  congr 1
  apply Lat.pt_bijective.1
  rw [pt_vertex, pt_vertex]
  change y.val.1.left.v i e = _
  erw [Path.left_v, min_eq_left h]

variable {k} in
lemma pull_perfect {Y X : Space k} [IsPerfect p X] [IsPerfect p Y]
    (a : Y ⟶ X) (N : QC X) (r : ℕ) :
    IsPullback (Hom.perfection p (Grass.pullback a N r))
      (perfection.proj .. ≫ Grass.π ..) (perfection.proj .. ≫ Grass.π ..) a := by
  rw [← Hom.perfection_proj, ← Hom.perfection_proj p (Grass.π N r)]
  exact ((Grass.isPullback a N r).perfection p).paste_vert
    (.of_vert_isIso ⟨Hom.perfection_proj p a⟩)

lemma extend_aux [Finite E] [IsPerfect p (paths p k w)]
    (N : QC (latSpace p k n E)) (hN : N.HasRank n) (r : ℕ)
    (v : chain p k [s] ≅ (Grass N r).perfection p)
    (hv : v.hom ≫ perfection.proj .. ≫ Grass.π .. = chain.src ..) :
    ∃ M : QC (paths p k w), M.HasRank n ∧
      ∃ u : paths p k (w ++ [s]) ≅ (Grass M r).perfection p,
        u.hom ≫ perfection.proj .. ≫ Grass.π .. = drop p k w s := by
  have right : IsPullback v.hom (chain.src ..) (perfection.proj .. ≫ Grass.π ..) (𝟙 _) :=
    .of_horiz_isIso ⟨by rwa [Category.comp_id]⟩
  have t := (pull_drop p k w s).paste_horiz right
  rw [Category.comp_id] at t
  exact ⟨_, hN.pull _, _, t.isoIsPullback_hom_snd _ _ (pull_perfect p _ _ _)⟩



-- above drop/extend auxiliary defs private by default

public section

variable [Fintype E] (σ : Equiv.Perm E)

theorem bridge [Grass.API] (h : ∀ w : List (Step n E), Preparation p k σ w) :
    Nonempty (Bridge p k (n := n) σ) := by
  let C (w) (l) (hl) := ((h w).frames l hl).columns
  refine ⟨{
    path := fun _ => path
    change_path := fun _ => change_path
    empty := empty ..
    extend := ?_
    frame := fun w l hl => frame (C w l hl _) hl
    over := fun _ _ _ _ _ _ => rfl
    lift := fun w l hl => framed_lift (C w l hl _) hl
    spans := fun w l hl => spans (C w l hl _)
    change_frame := fun _ _ _ _ _ _ _ φ _ _ hr => hr.map φ
    trail_lower := fun _ _ _ _ => rfl
    motion := fun w l _ u r pos _ _ a x =>
      ⟨fun _ hx => hx.act r pos a, motion ((trail ..).app x) ((trail ..).app _)
        _ (path_act r pos x a)⟩
  }⟩
  intro w s
  have := chain.panel_iso p k s
  have := (h w).chains.perfect
  obtain ⟨M, hM, u, hu⟩ := extend_aux p k w s _ (latSpace.hasRank_red ..) _
    (asIso (perfection.homLift p (chain.panel p k s))) (by
      rw [← Category.assoc, asIso_hom, perfection.homLift_proj, chain.panel_π])
  unfold Step.grRank at u hu
  exact ⟨M, hM, u, fun y i hi => by rw [hu]; exact drop_L _ _ _ _ y i hi⟩

theorem charge {l : ℕ∞} (x : std p k σ w l (CommAlgCat.of k k)) (b) (hx : Represents x b)
    (q : Slopes n E) (hq : HasSlopes σ b⁻¹ q)
    (a : E → ℤ) (ha : ∀ e, a (σ e) = a e) :
    ∑ e, (a e : ℚ) * ∑ i, q e i = Step.chargeSum w a := by
  refine (hq.sum (fun e => a e) (fun e => by rw [ha])).trans ?_
  rw [← hx.charge]
  push_cast
  rfl

theorem basic (h : OrbitTheorem p σ w) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (K : Type) [Field K] [Algebra k K] [CharP K p] [IsAlgClosed K]
      (x : std p k σ w l (CommAlgCat.of k K)) (b),
      Represents x b → (Space.point x ⊥ ∈ basicStd p k σ w l ↔ Basic σ b⁻¹) := by
  obtain ⟨D, hD⟩ := h.estimates w.length
  refine ⟨4 * D + 1, ?_⟩
  intro l hl k _ _ _ K _ _ _ _ x b hx
  rw [basicStd, Set.mem_preimage, ptMap_point]
  exact hx.basic_iff (D := D) hD hl

end
end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
