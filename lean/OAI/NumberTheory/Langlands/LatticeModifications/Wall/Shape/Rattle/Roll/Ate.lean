module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Cater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Engraving

/-!
# Pressure degree on the full incidence cycle

For Flash, Engraving, and high left frame level:
* Ration at this Wake.
* Cycle expense compared via `Ration`, with price `cream`.
* Thus volume = recipe via area (`calorie`).
This uses old+opposite price line **on the simultaneous incidence**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll

open _root_.CategoryTheory AG Space GD PressureRoots

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : S.Rattle}
  {B : Ordnance r.dst} {f : r.Flame A} {l l' m : ℕ}
  {k : S.Fits m l} {k' : r.dst.Fits m l'} {p : r.Roll A f.M B l l'}
  {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ} {V : ℝ} {ν : A.D.Trace}

lemma quote_glaze (h : p.Fair f) :
    p.Quote u v (linePull p.back.special.gdMap (f.glaze (u,v))) := by
  unfold Quote
  rw [Hdr.glaze,map_add,map_add]
  erw [p.back.special.pull_hrz le_rfl]
  refine congrArg _ ?_
  have e := h.seam (v ∘ r.perm)
  rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at e
  exact e

variable [Nonempty r.Hot]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]

lemma Wake.quote_cream (w : p.Wake f.stamp k k') (h : p.Fair f)
    (b : Recipe r) : p.Quote u v (linePull w.tab (b.cream k (u,v))) := by
  rw [w.glaze b h]
  exact quote_glaze h

variable [ChartChow R.k] {X : A.Rig} {c : Column X}

lemma Engraving.cast_line (e : p.Engraving u v V ν X c) (h : p.Fair f)
    (w : p.Wake f.stamp k k') (a : X.M.Map p.spool) (ha : a.layer.e = 1)
    (b : Recipe r) : linePull (w.traceMap a) (b.cream k (u,v)) = c.L := by
  rw [Wake.traceMap,linePull_trans]
  exact e.line a ha _ (w.quote_cream h b)

variable [NeZero l] [Crossing R.p R.k R.n R.E]
  [ECyAPI R.k] [ChartDimAPI R.k] [CateringAPI r]

lemma Engraving.ate (e : p.Engraving u v V ν X c)
    (h : p.Fair f) (bal : A.D.Balanced ν) (sock : S.Socket l)
    (w : p.Wake f.stamp k k') (lens : Lens w) :
    Ration w ∧ ∀ b : Recipe r,
      V = c.σ * (ν 1 * b.calorie (List.replicate S.dim (u,v)) / S.dim.factorial) := by
  have := CateringAPI.toast (r := r)
  refine ⟨ToastAPI.ration w lens sock,fun b => ?_⟩
  obtain ⟨a,ha⟩ := e.over
  rw [e.degree, ← w.dinner sock h lens b a ha e.valid X.r bal _ (by simp),
    List.map_replicate]
  have hq := e.line a ha _ (quote_glaze h)
  change linePull _ (linePull _ _) = _ at hq
  rw [← linePull_trans, ← a.special.gd_trans] at hq
  rw [← hq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
