module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Journey
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Extracting a model at the first hit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Journey

variable {W : Scheme.{0}} {a : W ⟶ B}

lemma extract (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i]
    {C : X.X.IdealSheafData} (h : X.Center ∅ C) (eq : C.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  have eq' : C.subschemeι.ker.comap T.j = i.ker := by rw [C.ker_subschemeι, eq]
  have le : C.subschemeι.ker ≤ (i ≫ T.j).ker := by
    rw [Hom.ker_comp, le_map_iff_comap_le, eq']
  let l := IsClosedImmersion.lift _ _ le
  have fac : l ≫ C.subschemeι = i ≫ T.j := IsClosedImmersion.lift_fac ..
  have sq := isPullback_of_isClosedImmersion _ _ _ _ fac.symm eq'
  have range : Set.range l = C.subschemeι ⁻¹' Set.range T.j := by
    rw [← Pullback.range_fst, ← sq.flip.isoPullback_inv_fst]
    change _ = Set.range (l ∘ sq.flip.isoPullback.inv)
    rw [Set.range_comp, sq.flip.isoPullback.inv.surjective.range_eq, Set.image_univ]
  have op : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have := IsProjective.of_isClosedImmersion C.subschemeι
  let q := C.subschemeι ≫ T.p
  have interior : Set.range l = q ⁻¹' V := by rw [range, T.interior]; rfl
  have ample : AmpleUnit V → AmpleUnit (Set.range l) := fun hv => by
    rw [range]; exact (T.ample hv).preimage _
  have over : q ≫ f = C.subschemeι ≫ X.π := by unfold q; rw [Category.assoc, T.over]
  have comm : l ≫ q = i ≫ a := by unfold q; rw [← Category.assoc, fac, Category.assoc, T.comm]
  let R : Journey f V (i ≫ a) h.scene := {
    p := q, proj := inferInstanceAs (IsProjective q), over := over
    j := l, op := op, comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun z => ?_⟩
  erw [Scene.free_empty, h.bare_scene, T.bare_iff hT]
  change _ ↔ z ∈ Set.range l
  rw [range]
  rfl

private lemma range_iff (i : U ⟶ W) [IsClosedImmersion i] (w : W) :
    w ∈ Set.range i ↔ i.ker.stalk w ≠ ⊤ := by
  rw [← mem_support_iff_stalk_ne_top]
  change _ ↔ w ∈ (i.ker.support : Set W)
  rw [i.support_ker, i.isClosedMap.isClosed_range.closure_eq]

private lemma eq_of_connected [IsLocallyNoetherian W] [PreconnectedSpace U]
    (i : U ⟶ W) [IsClosedImmersion i] {J : W.IdealSheafData} {w : W}
    (hw : J.stalk w ≠ ⊤) (e : ∀ v, J.stalk v ≠ ⊤ → J.stalk v = i.ker.stalk v) :
    J = i.ker := by
  have wr : w ∈ Set.range i := (range_iff i w).mpr (by rwa [← e w hw])
  let P := i ⁻¹' (J.support : Set W)
  have mem (u) : u ∈ P ↔ J.stalk (i u) ≠ ⊤ := mem_support_iff_stalk_ne_top _
  have eq : P = Set.univ := by
    have op : IsOpen P := by
      refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
      have ev := (J.fg.fgAt _).eventually_eq (i.ker.fg.fgAt _) (e _ ((mem u).mp hu))
      refine Filter.mem_of_superset (i.continuous.continuousAt.eventually ev) ?_
      intro v (hv : J.stalk (i v) = i.ker.stalk (i v))
      refine (mem v).mpr ?_
      rw [hv, ← range_iff]
      exact Set.mem_range_self _
    have cl : IsClosed P := J.support.isClosed.preimage i.continuous
    apply IsClopen.eq_univ ⟨cl,op⟩
    obtain ⟨u,rfl⟩ := wr
    exact ⟨u,(mem u).mpr hw⟩
  refine ext_stalk fun v => ?_
  by_cases hv : J.stalk v = ⊤
  · exact hv.trans (Eq.symm (by_contra fun hn => by
      obtain ⟨u,rfl⟩ := (range_iff i v).mpr hn
      exact (mem u).mp (by rw [eq]; trivial) hv))
  exact e v hv

private lemma first_hit [PreconnectedSpace U] [Smooth (a ≫ f)]
    (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (e : I.comap T.j = i.ker)
    (s : Step X Y) (h : s.Suitable False I)
    {w : W} (hw : s.C.stalk (T.j w) ≠ ⊤) :
    Vertical f V (i ≫ a) := by
  have bare (v) := (T.bare_iff hT _).mpr (Set.mem_range_self v)
  have empty : s.A = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
    have le := (s.center (T.j w)).wall_le hl
    exact hw (top_unique ((bare w l).ge.trans le))
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ f)
  apply T.extract hT i (empty ▸ s.center)
  refine eq_of_connected (w := w) i (by rwa [stalk_comap, Ne, map_top_iff]) ?_
  intro v hv
  rw [stalk_comap, Ne, map_top_iff] at hv
  rw [← e, stalk_comap, stalk_comap, h.shield _ hv (bare v) ?_]
  obtain ⟨c,hc⟩ := neat_ker (f := a ≫ f) i v
  refine ⟨c, clean_of_open (hy := (a ≫ f).smoothAt v) T.base ?_⟩
  rw [← stalk_comap, e]
  exact hc

private lemma extract_run [ConnectedSpace U] [Smooth (a ≫ f)] [IsQuasiProjective f]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (r : Run False X I)
    (T : Journey f V a X) (hT : T.Complete ∅)
    (e : I.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  induction r with
  | finish h =>
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact ((range_iff i _).mp (Set.mem_range_self u) (by
      rw [← e, stalk_comap, map_top_iff]
      exact (Scene.good_normal _).mp (h _))).elim
  | step s suit _ ih =>
    by_cases avoids : s.Avoids T.j
    · obtain ⟨T',q⟩ := T.step s avoids
      exact ih T' (q.complete hT (by simp)) ((q.transform _).trans e)
    · obtain ⟨w,ne⟩ := not_forall.mp avoids
      exact first_hit T hT i e s suit ne

end Journey

lemma vertical_connected {W : Scheme.{0}} [ConnectedSpace U]
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  obtain ⟨X,T,hT⟩ := vertical_open f a
  exact Journey.extract_run i (X.run False (i.ker.map T.j)) T hT (comap_map _ _)

end OAI.NumberTheory.Transcendence.Resolution
