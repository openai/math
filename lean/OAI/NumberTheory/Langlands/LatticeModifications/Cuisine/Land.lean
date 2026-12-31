module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Merge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Voyage

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring

/-!
# Landing

Obtain a context with a prescribed bill, optionally compatible with a
given inventory. Obtain a global context at a final stamp.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {s : Station I} {A : I → Tokens} {t : Stamp M} {x : Qty} {c : ℝ}

lemma land {r}
    (stock : WellStocked s.U s.K s.F) (roles : ManyRoles s.U r) (h : t.Normal s)
    (sp : RoleSpare s.U A) (be : s.Before A t.text) (xs : s.F.supports x)
    (d : D) (pos : 0 ≤ c) :
    ∃ l : Context M D, l.stamp = t ∧ l.OK s ∧ l.sheet.tag = fare I x d ∧
      rank M s.U l.pre.box = c ∧ Parcel M s r l.pre ∧ l.Use s A := by
  choose E rankE using fun i => (M.bench i).has_rank _ pos
  obtain ⟨B,u,b⟩ := stock.has_opening.choose_spec.signedAmmo roles sp xs
  let a : Sheet M.N D := ⟨.word B E, fare I x d⟩
  have word : a.box.use = B := Batch.use_word ..
  have rank (i) : weight M a.box i = c :=
    (weight_word M B E i).trans (rankE i)
  have v := word.symm ▸ u
  have p : Parcel M s r a :=
    ⟨⟨.const xs,v.toAllowed,b.mono (fun i b j => by
        dsimp [a]
        rw [Batch.word_term]
        exact ⟨rfl,b.2.2.1⟩)⟩,
      v,c,.of_forall fun i => (rank i).le⟩
  refine ⟨⟨t,a⟩,rfl,⟨h,p.free,?_⟩,Context.tag ..,
    (tendsto_const_nhds.congr fun i => (rank i).symm).limUnder_eq,p,?_,be⟩
  · change s.Before a.box.use _
    rw [word]
    filter_upwards [b,h.allowed.valid] with i b using b.2.2.2 _
  · change ∀ᶠ i in s.U.f, Disjoint (a.box.use i) _
    rw [word]
    exact b.mono fun _ h => h.1.symm

lemma land_global {ι : Type} {e : Edict M D ι} (b : e.Basic) (h : t.Final e.st)
    (xs : e.st.F.supports x) (d : D) (pos : 0 ≤ c) :
    ∃ l : Context M D, l.stamp = t ∧ l.Global e ∧ l.sheet.tag = fare I x d ∧
      rank M e.st.U l.pre.box = c := by
  obtain ⟨⟨_,a⟩,rfl,o,u,r,p,-⟩ := land b.stock b.exterior_roles h.1
    .empty (.of_forall fun _ => Kit.empty_before _ _) xs d pos
  exact ⟨_,rfl,⟨o,fun q k => h.to_use p k.toParcel
    (.of_forall fun _ => disjoint_compl_left)⟩,u,r⟩

lemma harbor {l : Context M D} (h : l.OK s) (u : l.Use s A) :
    apartFrom s l.sheet.box.use A := by
  have z : l.stamp.batch.Clean s.U := (h.stamp.marked (D := D)).clean
  have t := z.use_mul h.parcel.clean
  rw [Stamp.use] at t
  filter_upwards [t,u.1,u.2.disjoint] with i t p h
  exact (Finset.disjoint_union_left.mpr ⟨h.symm,p⟩).mono_left t

lemma land_swell (stock : WellStocked s.U s.K s.F) (h : t.Normal s)
    (sp : RoleSpare s.U A) (be : s.Before A t.text) (white : s.F.White x)
    (pos : 0 ≤ c) :
    ∃ a, Swell M s x a (fun _ => x) t.mark c ∧ apartFrom s a.use A := by
  obtain ⟨l,rfl,o,q,rfl,-,u⟩ := land stock .univ h sp be white.supports (0 : ℚ) pos
  refine ⟨_, ⟨?_,white,o.hasMass⟩,harbor o u⟩
  have g := o.marked.resetYaw ()
  rw [q] at g; exact g

lemma placed_final {n} {φ : Flight M n} {y}
    (stock : WellStocked s.U s.K s.F) (valid : φ.Valid s y) (h : t.Final s)
    (white : s.F.White x) (pos : 0 ≤ c) :
    ∃ a, Wage.Placed s φ t.mark x c a := by
  have u := valid.setup.usage
  have be := h.2 _ u.toAllowed u.spare
  obtain ⟨_,g,d⟩ := land_swell stock h.1 u.spare.roleSpare be white pos
  exact ⟨_, ⟨_,g⟩, d, be⟩

section splitting

variable {X Y : Station I} {g : X.Fork Y s} {m n : I → Marker}

lemma final_left (h : t.Final s) (e : g.Sync m n t.mark) :
    ∃ l : Stamp M, l.Final X ∧ l.mark = m := by
  choose a w using fun i => (M.bench i).has_rank _
    (inv_nonneg.mpr (show 0 < X.unit m i from Scale.unit_pos ..).le)
  refine ⟨⟨m,a⟩, e.final_stamp_left h (e.normal_left h.1 (tendsto_const_nhds.congr fun i => ?_)),rfl⟩
  dsimp only
  rw [w,mul_inv_cancel₀ (show 0 < X.unit m i from Scale.unit_pos ..).ne']

lemma split_final (g : X.Fork Y s) (h : t.Final s) :
    ∃ l r : Stamp M, l.Final X ∧ r.Final Y ∧ g.Sync l.mark r.mark t.mark := by
  have e := g.cut_sync (h.1.mark.mono fun _ h => h.1)
  obtain ⟨_,l,u⟩ := final_left h e
  obtain ⟨_,r,v⟩ := final_left h e.symm
  exact ⟨_,_,l,r,by rwa [u,v]⟩

end splitting

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
