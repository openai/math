module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall

/-!
Transfer inspectors for wall crossing. On an arrow of the special port
over an identity, projected actor has trivial closing component. Lift to
a full actor with trivial closing component and use it to transfer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Shape Canal

private lemma high {n : ℕ∞} (pos : 0 < n) {C} {a : T.Actor n C}
    (ha : a.Fits 0) (e : ∀ i, (a i).2 = 1) :
    ∃ b : T.Actor ⊤ C, b.Fits 0 ∧ Actor.lower le_top b = a ∧
    ∀ i, Actor.close i b = 1 := by
  obtain ⟨c,hc,rfl⟩ := liftActor pos le_top ha
  let b : T.Actor ⊤ C := fun i => ((c i).1,1)
  refine ⟨b,hc,funext (fun i => Prod.ext rfl ((map_one _).trans (e i).symm)),?_⟩
  exact fun i => map_one (Gauge.map (R.jetRat C))

variable {A : Ordnance S} {r : S.Rattle} {B : Ordnance r.dst}
    {F : r.Flame A} {m n : ℕ} {s : r.Roll A F.M B m n}

private lemma end_rivets {l k : ℕ∞} (h : k ≤ l) {C}
    {a : S.Actor l C} {b : r.dst.Actor k C}
    (e : r.Rivets (Actor.lower (min_le_left l k) a)
      (Actor.lower (min_le_right l k) b)) (ea : a = 1) (i) : (b i).2 = 1 := by
  have e' : ∀ {p} (le : p ≤ k), p = k → (Actor.lower le b i).2 = 1 → (b i).2 = 1 := by
    rintro _ _ rfl; rw [Actor.lower_refl]; exact id
  subst a
  apply e' _ (min_eq_right h)
  rw [← e.close,map_one]
  rfl


lemma backlit_wall (z : r.Hot) (body : A.Body) (fair : s.Fair F)
    (run : Runs (wall r A.T).current s.arch) :
    Backlit A s.arch (wall r A.T).dot := by
  refine ⟨fun {Y} => body.uniq_rise _ (Y := Y.cell) fair.polarized,body,
    ⟨_,run,(wall r A.T).paired⟩,?_⟩
  intro C a ha i j meet
  have q : (s.left.arr.app a).actor = 1 := (Actor.lower_refl _).trans ha
  have pos : 0 < (n : ℕ∞) := by exact_mod_cast s.npos
  obtain ⟨b,hb,eb,e⟩ := high pos (s.right.arr.app a).fits
    (end_rivets (ENat.natCast_le_natCast.mpr s.ge) ((fair.seeded z).rivets a) q)
  refine ⟨b,hb,eb,?_⟩
  rcases meet with ⟨d,c,h,rfl,rfl⟩ | dark
  · refine .inl ⟨d,c.act b hb,?_,rfl,(c.act_inspector ..).symm⟩
    refine Eq.trans (funext fun i => ?_) h
    rw [Badge.act_g,e,inv_one,mul_one]
  · right
    rintro ⟨d,hd⟩
    refine dark ⟨d.act b⁻¹ hb.inv, ?_⟩
    rw [Badge.act_data,hd]
    exact (r.dst.atlasAct ⊤).act_inv

lemma dot_wall [Subsingleton R.I] (i : R.I) :
    (fun {_} c d => c.g i = d.g i : Bows S r.dst) = (fun {_} => (wall r A.T).dot) := by
  funext _ c d
  exact propext ⟨fun h => funext fun j => (Subsingleton.elim i j) ▸ h,
    fun h => congrFun h i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
