module
public import OAI.NumberTheory.RankCircuits.LT.Match.Local
public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches

/-! Multiply matching amplitudes supported disjointly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Match

lemma view_map {r : Row} {v : Spot F r} {w : Spot E r} (f : F →+* E) (h : w.under f = v)
    (g : GL2 (Ade F)) :
    GL2.map w.place.read (GL2.map (Ade.map f) g) =
      GL2.map (Spot.map f h) (GL2.map v.place.read g) := by
  ext <;> simp [Place.read_def]
  · exact (Spot.map_read f h (g.a r)).symm
  · exact (Spot.map_read f h (g.b r)).symm
  · exact (Spot.map_read f h (g.c r)).symm
  · exact (Spot.map_read f h (g.d r)).symm

end Match

namespace Rooted

lemma map {S : Set (Place F)} {g} (h : Rooted S g) (f : F →+* E) :
    Rooted (Place.under f ⁻¹' S) (GL2.map (Ade.map f) g) := by
  rintro ⟨r,w⟩ hw
  rw [Match.view_map (w:=w) f rfl g, h (w.under f).place hw, map_one]

lemma traceDet_joint {S T : Set (Place E)} {x y} (hx : Rooted S x) (hy : Rooted T y)
    (d : Disjoint S T) :
    traceDet (x*y) = traceDet x + traceDet y - traceDet 1 := by
  have e (w : Place E) :
      Prod.map w.read w.read (traceDet (x*y)) = Prod.map w.read w.read (traceDet x)
        + Prod.map w.read w.read (traceDet y) - Prod.map w.read w.read (traceDet 1) := by
    rw [← traceDet_map, ← traceDet_map, ← traceDet_map, ← traceDet_map, map_mul, map_one]
    by_cases hw : w ∈ S
    · rw [hy w (Set.disjoint_left.mp d hw), mul_one, add_sub_cancel_right]
    · rw [hx w hw, one_mul, add_sub_cancel_left]
  apply Prod.ext <;> apply Ade.ext_place <;> intro w
  · rw [Prod.fst_sub, Prod.fst_add, map_sub, map_add]
    exact congrArg Prod.fst (e w)
  · rw [Prod.snd_sub, Prod.snd_add, map_sub, map_add]
    exact congrArg Prod.snd (e w)

variable {t : Flight F E} {S T : Set (Place F)}
local notation "lift" => Set.preimage (Place.under t.i)
local notation "tw" => GL2.map (Ade.map t.job)

lemma flight_iter {x} (h : Rooted (lift S) x) (n : ℕ) :
    Rooted (lift S) (tw^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (ih.map _).mono ?_
    have e : t.job.comp t.i = t.i := RingHom.ext fun x => (t.fixed _).mpr ⟨x,rfl⟩
    intro w
    change ((w.spot.under t.job).under t.i).place ∈ S → (w.spot.under t.i).place ∈ S
    rw [← Spot.under_comp, e]
    exact id

lemma flight_fold {x} (h : Rooted (lift S) x) (n : ℕ) :
    Rooted (lift S) (bfold tw n x) := by
  induction n with
  | zero => rw [bfold_zero]; exact one _
  | succ n ih => rw [bfold_succ]; exact ih.mul (h.flight_iter n)

lemma flight_fold_mul {x y} (hx : Rooted (lift S) x) (hy : Rooted (lift T) y)
    (d : Disjoint S T) (n : ℕ) :
    bfold tw n (x*y) = bfold tw n x * bfold tw n y :=
  bfold_mul tw x y (fun i j =>
    (hy.flight_iter i).commute (hx.flight_iter j) (d.symm.preimage _)) _

lemma joint_up {x y} (hx : Rooted (lift S) x) (hy : Rooted (lift T) y)
    (d : Disjoint S T) :
    t.castUp (x*y) = t.castUp x + t.castUp y - traceDet 1 := by
  unfold Flight.castUp
  rw [hx.flight_fold_mul hy d]
  exact (hx.flight_fold _).traceDet_joint (hy.flight_fold _) (d.preimage _)

lemma joint_down (t : Flight F E) {x y} (hx : Rooted S x) (hy : Rooted T y)
    (d : Disjoint S T) :
    t.castDown (x*y) = t.castDown x + t.castDown y - traceDet 1 := by
  unfold Flight.castDown
  rw [map_mul]
  exact (hx.map _).traceDet_joint (hy.map _) (d.preimage _)

end Rooted

private lemma joint {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {A B : Amp G} {S T : Set G} (a : A.Within S) (b : B.Within T)
    {p : G → X} {j : X × X → X} (hp : Continuous p) (hj : Continuous j)
    (e : ∀ x ∈ S, ∀ y ∈ T, p (x*y) = j (p x,p y)) :
    (A*B).push p = ((A.push p).prod (B.push p)).push j := by
  rw [mul_def, push_push _ (by fun_prop) hp,
      prod_push _ _ hp hp, push_push _ (by fun_prop) hj]
  exact (a.prod b).push_eq (by fun_prop) (by fun_prop) fun _ h => e _ h.1 _ h.2

lemma Flight.Matches.mul {t : Flight F E} {S T : Set (Place F)}
    {A B : Amp (GL2 (Ade E))} {C D : Amp (GL2 (Ade F))}
    (a : t.Matches A C) (b : t.Matches B D)
    (ha : A.Local (Place.under t.i ⁻¹' S)) (hc : C.Local S)
    (hb : B.Local (Place.under t.i ⁻¹' T)) (hd : D.Local T) (d : Disjoint S T) :
    t.Matches (A*B) (C*D) := by
  let X := Ade E × Ade E
  have hj : Continuous (fun z : X × X => z.1 + z.2 - traceDet 1) := by unfold X; fun_prop
  unfold Flight.Matches at *
  rw [joint ha hb t.continuous_castUp hj (fun _ hx _ hy => Rooted.joint_up hx hy d),
      joint hc hd t.continuous_castDown hj (fun _ hx _ hy => Rooted.joint_down t hx hy d), a, b]

end OAI.NumberTheory.RankCircuits.LT
