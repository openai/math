module

public import OAI.NumberTheory.Langlands.Carries
public import OAI.NumberTheory.Langlands.FundamentalCurve.Formula

/-!
# Pulling profiles back

On a unary leg use the turn rule. For pairs of legs:
* if the legs stay distinct, use the shift/flip rules;
* if not, the permission condition guarantees transversality and we use
  the diagonal formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.TimeGroup OAI.NumberTheory.Langlands.HeckeLFunctions Permission
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

open Context

variable {G : Ground} {P Q : Permission G.Z} (f : P ⟶ Q)

private def expected :
    (i : Q.Marker) → (i.Part G.Pt →ₗ[ℝ] P.Dvs G.Pt) → Prop
  | .unary i, L =>
    let x := f.sub.label i
    ∀ p, ∃ q, L p = P.unary G.Pt x.leg q ∧
      ∀ χ, q χ = scale x.z * p.val (x.z • χ)
  | .graph a, L =>
    let x := f.sub.label a.i
    let y := f.sub.label a.j
    (∀ h : x.leg < y.leg, ∀ p, ∃ q, L p = P.graph G.Pt ⟨_, _, h⟩ q ∧
      ∀ z, q.val z = scale x.z * p.val (x.z * z / y.z)) ∧
    (∀ h : y.leg < x.leg, ∀ p, ∃ q, L p = P.graph G.Pt ⟨_, _, h⟩ q ∧
      ∀ z, q.val z = scale z⁻¹ * (scale x.z * p.val (x.z * z⁻¹ / y.z))) ∧

    (x.leg = y.leg → ∀ p, ∃ q, L p = P.unary G.Pt x.leg q ∧
      ⇑q = Ground.traceFn x.z y.z p)

private lemma spec {H : Q.Dvs G.Pt →ₗ[ℝ] P.Dvs G.Pt}
    (h : ∀ i, expected f i (H.comp (i.incl G.Pt))) :
    G.IsDivPull f H where
  unary i p := h (.unary i) (ccFull G.Pt p)
  graph_lt a p hlt := (h (.graph a)).1 hlt p
  graph_gt a p hgt := (h (.graph a)).2.1 hgt p
  graph_eq a p he := by
    obtain ⟨q, hq, hq'⟩ := (h (.graph a)).2.2 he p
    exact ⟨q, hq, congrFun hq'⟩

variable {k : Type} [CommRing k] [ContinuousConstSMul G.Z G.Pt]
variable {F : Frame k G.Z} {sep : Bool}
variable {M : Marks G.Pt (F.stage sep (free G.Z 1))}
variable {N : Marks G.Z (F.stage sep (free G.Z 2))}
variable (hh : F.PatternLaws sep M N)

omit [ContinuousConstSMul G.Z G.Pt] in
/-- The three cases where we pull a marker back along a twist. -/
private lemma of_twist (i : Q.Marker) (j : P.Marker)
    (d : Pattern.Twist (j.Space G.Pt) (i.Space G.Pt))
    (hd : d.base ⁻¹' i.region G.Pt ⊆ j.region G.Pt)
    (hj : (fun a => (f.sub.label a).leg) '' i.legs = j.legs)
    (h : ∀ b,
      ((F.powerMarking sep M N Q i).ord b).restrict (F.sub sep f.sub) =
        (F.powerMarking sep M N P j).ord (b.twist d))

    (hex : ∀ φ : i.Part G.Pt →ₗ[ℝ] j.Part G.Pt,
      (∀ p x, (φ p).val x = d.factor x * p.val (d.base x)) →
      expected f i ((j.incl G.Pt).comp φ)) :
    ∃ L, F.CarriesOne sep M N f i L ∧ expected f i L := by
  obtain ⟨φ, hm, he, hp⟩ := d.exists_map hd
  refine ⟨_, ⟨j, φ, hj, ⟨hm, ?_⟩, fun _ => rfl⟩, hex φ he⟩
  intro s
  obtain ⟨t, ht⟩ := hp s
  refine ⟨t, fun p h0 hs => ?_⟩
  obtain ⟨hs', ht'⟩ := ht p h0 hs
  exact ⟨hs', by rw [h, ht']⟩

include hh

private lemma unary_ex (i : Fin Q.n) :
    ∃ L, F.CarriesOne sep M N f (.unary i) L ∧ expected f (.unary i) L := by
  let x := f.sub.label i
  refine of_twist f _ (.unary x.leg) (G.ptTwist x.z) (Set.subset_univ _) (Set.image_singleton ..)
    ?_ (fun φ he p => ⟨(φ p).val, rfl, he p⟩)
  intro b
  change ((M.ord b).restrict _).restrict _ = (M.ord (Pattern.turn b x.z)).restrict _
  have he : f.sub ≫ (coord _ i).toOne =
      (coord _ x.leg).toOne ≫ Context.shift _ x.z := by ext <;> simp [x]
  rw [← hh.turn, restrict_sub_comp, restrict_sub_comp, he]

variable (a : PairIdx Q.n)

private lemma lt_ex (hlt : (f.sub.label a.i).leg < (f.sub.label a.j).leg) :
    ∃ L, F.CarriesOne sep M N f (.graph a) L ∧ expected f (.graph a) L := by
  let x := f.sub.label a.i
  let y := f.sub.label a.j
  refine of_twist f _ (.graph ⟨_, _, hlt⟩) (Pattern.shiftTwist x.z y.z) ?_ ?_ ?_ ?_
  · intro z hz
    change G.Z at z
    have h := (respect_iff _).mp f.respect a (x.z * z / y.z) hz
    rw [allowed_lt (by exact hlt)] at h
    simpa [x, y] using h
  · simp [Marker.legs, Set.image_insert_eq]
  · intro b
    change ((N.ord b).restrict _).restrict _ = (N.ord (Pattern.shift b x.z y.z)).restrict _
    have he : f.sub ≫ Context.pair (coord _ a.i) (coord _ a.j) =
        Context.pair (coord _ x.leg) (coord _ y.leg) ≫ pairShift x.z y.z := by
      refine Context.hom_ext (fun j => ?_)
      change Fin 2 at j
      fin_cases j <;> ext <;> simp [pairShift, x, y]
    rw [← hh.shift, restrict_sub_comp, restrict_sub_comp, he]
  · intro φ he
    exact ⟨fun _ p => ⟨φ p, rfl, he p⟩, fun h => (hlt.not_gt h).elim, fun h => (hlt.ne h).elim⟩

private lemma gt_ex (hlt : (f.sub.label a.j).leg < (f.sub.label a.i).leg) :
    ∃ L, F.CarriesOne sep M N f (.graph a) L ∧ expected f (.graph a) L := by
  let x := f.sub.label a.i
  let y := f.sub.label a.j
  refine of_twist f _ (.graph ⟨_, _, hlt⟩)
    (Pattern.flipTwist.thenTwist (Pattern.shiftTwist x.z y.z)) ?_ ?_ ?_ ?_
  · intro z hz
    change G.Z at z
    have h := (respect_iff _).mp f.respect a (x.z * z⁻¹ / y.z) hz
    rw [allowed_gt (by exact hlt)] at h
    simpa [x, y] using h
  · rw [Marker.legs, Marker.legs, Set.image_insert_eq, Set.image_singleton]
    exact Set.pair_comm ..
  · intro b
    rw [Pattern.Twist.twist_then]
    change ((N.ord b).restrict _).restrict _ = (N.ord (Pattern.shift b x.z y.z).flip).restrict _
    have he : f.sub ≫ Context.pair (coord _ a.i) (coord _ a.j) =
        Context.pair (coord _ y.leg) (coord _ x.leg) ≫ pairSwap G.Z ≫ pairShift x.z y.z := by
      refine Context.hom_ext (fun j => ?_)
      change Fin 2 at j
      fin_cases j <;> ext <;> simp [pairShift, pairSwap, x, y]
    rw [← hh.flip, ← hh.shift, restrict_sub_comp, restrict_sub_comp, restrict_sub_comp, he]
    rw [Category.assoc]

  · intro φ he
    refine ⟨fun h => (hlt.not_gt h).elim, fun _ p => ⟨φ p, rfl, fun z => ?_⟩,
      fun h => (hlt.ne' h).elim⟩
    exact (he p z).trans (mul_assoc ..)

variable [G.Places] [G.IntersectionRules] [T2Space G.Pt]

private lemma eq_ex (he : (f.sub.label a.i).leg = (f.sub.label a.j).leg) :
    ∃ L, F.CarriesOne sep M N f (.graph a) L ∧ expected f (.graph a) L := by
  let x := f.sub.label a.i
  let y := f.sub.label a.j
  have hx : x.z / y.z ∉ Q.perm a := by
    intro h
    have h' := (respect_iff _).mp f.respect a _ h
    rw [allowed_eq (by exact he)] at h'
    exact h' (by simp [x, y])
  obtain ⟨φ, hm, hφ, hp⟩ := Ground.diagonal hx
  let j : P.Marker := .unary x.leg
  refine ⟨(j.incl G.Pt).comp φ,
    ⟨j, φ, ?_, ⟨hm, ?_⟩, fun _ => rfl⟩, ?_⟩
  · simp [Marker.legs, j, Set.image_insert_eq, x, he]
  · intro s
    obtain ⟨t, ht⟩ := hp s
    refine ⟨t, fun p h0 hs => ?_⟩
    obtain ⟨hs', ht'⟩ := ht p h0 hs
    refine ⟨hs', ?_⟩
    have hx' : x.z / y.z ∉ (Pattern.bulge s.val p.val).carrier :=
      fun h => hx (Set.union_subset s.2 p.2 h)
    change ((N.ord _).restrict _).restrict _ = (M.ord _).restrict _

    have he' : f.sub ≫ Context.pair (coord _ a.i) (coord _ a.j) =
        (coord _ x.leg).toOne ≫ pairDiag x.z y.z := by
      refine Context.hom_ext (fun l => ?_)
      change Fin 2 at l
      fin_cases l <;> ext <;> simp [pairDiag, x, y, he]
    rw [← hh.transverse hx' ht', restrict_sub_comp, restrict_sub_comp, he']
  · exact ⟨fun h => (h.ne he).elim, fun h => (h.ne' he).elim,
      fun _ p => ⟨(φ p).val, rfl, hφ p⟩⟩

lemma divPull_ok :
    F.Carries sep M N f (G.divPull f) ∧ G.IsDivPull f (G.divPull f) := by
  obtain ⟨H, hH, h⟩ := F.exists_carries sep M N (f := f) (expected f) (by
    rintro (i | a)
    · exact unary_ex f hh i
    · rcases lt_trichotomy (f.sub.label a.i).leg (f.sub.label a.j).leg with h | h | h
      · exact lt_ex f hh a h
      · exact eq_ex f hh a h
      · exact gt_ex f hh a h)
  rw [(spec f h).divPull_eq]
  exact ⟨hH, spec f h⟩

lemma divPull (hM : Function.Injective M.ord) (hN : Function.Injective N.ord) :
    G.DivPull where
  spec f := (hh.divPull_ok f).2
  id _ := (hh.divPull_ok _).1.unique (F.carries_id sep M N _) hM hN
  comp f g := (hh.divPull_ok _).1.unique ((hh.divPull_ok f).1.comp (hh.divPull_ok g).1) hM hN

  mono f := (hh.divPull_ok f).1.mono

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws
