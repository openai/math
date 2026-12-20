/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Feedback
public import OAI.NumberTheory.RankCircuits.Spectral.EntrySum
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Hull
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
  (V : (C.views g).Obj) (I : NSA.Obj.{0}) [G.Small I] [g.Small I]

namespace Obj

/-- I copies of V. -/
abbrev rack : (C.views g).Obj :=
  ⟨Πₕ _ : I, V.carrier, V.unit, V.pos, by
    rw [HX.Obj.dim_pi (fun _ : I => V.carrier), Scale.sum_const, mul_div_assoc]
    rtrop [V.bounded, g.small_mod I, V.le],
  V.le⟩

variable {I}

abbrev post (i : I) : V.carrier ⟶ₕ (V.rack I).carrier :=
  Hom.single (fun _ => V.carrier) i

abbrev pick (i : I) : (V.rack I).carrier ⟶ₕ V.carrier :=
  Hom.eval (fun _ => V.carrier) i

@[legal] theorem legal_rack : Legal (@rack G g κ C) := by unfold rack; legal
@[legal] theorem legal_post : Legal (@post G g κ C) := by unfold post; legal
@[legal] theorem legal_pick : Legal (@pick G g κ C) := by unfold pick; legal

theorem pick_post (i j : I) [Decidable (i = j)] :
    (V.pick i).comp (V.post j) = if i = j then Hom.id _ else 0 := by
  unfold post pick; ext; split
  · subst i; simp (disch := licit)
  · rename_i h; simp (disch := licit) [Hom.eval_single_of_ne (A := fun _ => V.carrier) h]

end Obj

variable {V I}

namespace Pt

/-- Product point. -/
structure Packed (p : (V.rack I).Pt) (x : I → V.Pt) : Prop where
  post (i : I) : (x i).Entry (V.post i) p
  pick (i : I) : p.Entry (V.pick i) (x i)

theorem pack [(C.views g).BoxCompact] [Nonempty I] (x : I → V.Pt)
    (a : g.R) (h : ∀ i, V.const a ≤ x i) (l : Legal x := by legal) :
    ∃ p, Packed p x := by
  classical
  let t := (V.rack I).const a
  let w := fun i => (x i).feed (V.post i) t rfl
  have lw : Legal w := by legal
  refine ⟨hull w, fun i => (entry_feed (P:=x i) (Q:=t) (f:=V.post i) rfl).right (le_hull lw i), ?_⟩
  intro i; apply Entry.of_isLUB (W:=V) (V:=V.rack I) rfl (hull_spec lw)
  rintro _ ⟨j,rfl⟩
  unfold w; rw [feed_entry (V:=V) (W:=V.rack I) (U:=V) rfl rfl]
  refine ⟨?_,(Entry.const a).right (h i)⟩
  rw [V.pick_post]; split
  · subst j; exact Entry.id
  · exact Entry.zero

end Pt

theorem Obj.patchwork (V : (C.views g).Obj) (I : NSA.Obj.{0}) [G.Small I] [g.Small I] :
    (∑ₕ i : I, (V.post i).comp (V.pick i)) = Hom.id _ :=
  Hom.sum_single_eval (fun _ => V.carrier)

namespace Pt.Packed

variable {p : (V.rack I).Pt} {x : I → V.Pt} {W : (C.views g).Obj} {q : W.Pt}

theorem from_bank {f : (V.rack I).carrier ⟶ₕ W.carrier} (h : Packed p x) :
    p.Entry f q ↔ ∀ i, (x i).Entry (f.comp (V.post i)) q := by
  refine ⟨fun d i => (h.post i).comp d, fun d => ?_⟩
  rw [← Hom.comp_id f, ← V.patchwork I, Hom.comp_sum]
  refine Entry.sum ?_; intro i
  rw [← Hom.comp_assoc]
  exact (h.pick i).comp (d i)

theorem to_bank {f : W.carrier ⟶ₕ (V.rack I).carrier} (h : Packed p x)
    (e : W.unit = V.unit) :
    q.Entry f p ↔ ∀ i, q.Entry ((V.pick i).comp f) (x i) := by
  refine ⟨fun d i => d.comp (h.pick i) e, fun d => ?_⟩
  rw [← Hom.id_comp f, ← V.patchwork I, Hom.sum_comp]
  refine Entry.sum ?_; intro i
  rw [Hom.comp_assoc]
  exact (d i).comp (h.post i) e

end Pt.Packed

end OAI.NumberTheory.RankCircuits.Arena
