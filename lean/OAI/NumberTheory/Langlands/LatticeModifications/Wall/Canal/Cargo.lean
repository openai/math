module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo

/-!
# # Projecting payloads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}
  {X : Space R.k} {G : GD X} {l l' j j' : ℕ∞}

lemma forget_id : (S.forgetMap (le_refl j)).arr = 𝟙 _ :=
  hom_ext (fun _ _ => Reframe.Arrow.ext (forget_refl _) (Actor.lower_refl _))

lemma forget_comp (a : j ≤ l) (b : j' ≤ j) :
    (S.forgetMap a).arr ≫ (S.forgetMap b).arr = (S.forgetMap (b.trans a)).arr :=
  hom_ext (fun _ _ => Reframe.Arrow.ext (forget_forget ..) (Actor.lower_lower ..))

lemma matrix_comm (r : S.Rotor) (a : j ≤ l) :
    (S.forgetMap a).arr ≫ (r.matrixMap j).arr =
      (r.matrixMap l).arr ≫ (r.dst.forgetMap a).arr :=
  hom_ext (fun _ _ => Reframe.Arrow.ext (r.matrix_forget ..) (r.actor_lower ..))

lemma lower_turn {r : S.Rotor} {f f'} {F : G.Map (S.gd l) f}
    {F' : G.Map (r.dst.gd l') f'}
    (p : r.Payload F F') (a : j ≤ l) (b : j' ≤ l') (c : j' ≤ j) :
    r.Payload (F.trans (S.forgetMap a)) (F'.trans (r.dst.forgetMap b)) := by
  obtain ⟨_,eqn⟩ := p
  refine ⟨c,?_⟩
  change F'.arr ≫ _ = (F.arr ≫ _) ≫ _
  rw [eqn,Category.assoc,Category.assoc,Category.assoc,← matrix_comm,
    ← Category.assoc (S.forgetMap a).arr,← Category.assoc (S.forgetMap _).arr,
    forget_comp,forget_comp]
section
variable {m s : ℕ∞} (k : S.Fits m j) (a : j ≤ l)

lemma run_comm : (S.forgetMap a).arr ≫ (S.runMap k).arr = (S.runMap (k.right a)).arr := by
  rw [← S.cross_run_arr k (k.right a) le_rfl a,
      S.cross_run_arr (k.right a) _ le_rfl le_rfl,forget_id,Category.id_comp]

lemma run_obj : S.forget a ≫ S.run k = S.run (k.right a) :=
  GD.sameObj (F := (S.forgetMap a).trans (S.runMap k)) (F' := S.runMap _) (run_comm ..)

lemma trim_comm : S.forget a ≫ S.trimmings k = S.trimmings (k.right a) := by
  rw [trimmings, ← Category.assoc, run_obj]
  rfl

variable (i : R.I) {w} (hw : (S.profile i).word = w) (hs : S.throttle m = s)

lemma voy_obj : S.forget a ≫ S.voyage k i hw = S.voyage (k.right a) i hw := by
  subst w
  rw [voyage_id, ← Category.assoc, run_obj]
  rfl

lemma voy_comm : (S.forgetMap a).arr ≫ (S.voyageMap k i hw hs).arr =
    (S.voyageMap (k.right a) i hw hs).arr := by
  subst w s
  change _ ≫ (S.runMap k).arr ≫ _ = _
  rw [← Category.assoc,run_comm]
  rfl

end
lemma lower_wall {r : S.Rattle} {i τ} {h : (r.tip i).info = some τ} {e}
    {f f'} {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'}
    (p : r.Payload h F F' e) (a : j ≤ l) (b : j' ≤ l') :
    r.Payload h (F.trans (S.forgetMap a)) (F'.trans (r.dst.forgetMap b)) e where
  aux _ _ := by
    rw [Category.assoc,Category.assoc,trim_comm,trim_comm]
    exact p.aux ..
  gear k k' hs hs' := by
    obtain ⟨z,Z,hx,hy,hx',hy',se⟩ := p.gear (k.right a) (k'.right b) hs hs'
    refine ⟨z,Z,?_,?_,?_,?_,se⟩
    · rw [Category.assoc f, voy_obj]
      exact hx
    · change _ = (F.arr ≫ _) ≫ _
      erw [Category.assoc F.arr, voy_comm]
      exact hy
    · rw [Category.assoc f', voy_obj]
      exact hx'
    · change _ = (F'.arr ≫ _) ≫ _
      erw [Category.assoc F'.arr, voy_comm]
      exact hy'
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
