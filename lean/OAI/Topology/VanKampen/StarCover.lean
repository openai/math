import OAI.Topology.VanKampen.Descent

/-!
For a central open set with disjoint satellites, the fundamental group has the universal property
determined by the pieces and the connected components of their intersections.
-/

/-! ## Fundamental group of a star -/

namespace OAI.Topology.VanKampen

noncomputable section

open Set
open MulAut (conj)
open scoped unitInterval Function
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G]

structure StarCover (ι κ X : Type*) [TopologicalSpace X] where
  U : Set X
  V : ι → Set X
  E : ι → κ → Set X
  center : U
  satellitePt : ∀ i, V i
  edgePt : ∀ i j, E i j
  edge_subset_center : ∀ i j, E i j ⊆ U
  edge_subset_satellite : ∀ i j, E i j ⊆ V i
  cover_inter : ∀ {x i}, x ∈ U → x ∈ V i → ∃ j, x ∈ E i j
  cover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i
  disjoint_satellites : Pairwise (Disjoint on V)
  disjoint_edges : ∀ i, Pairwise (Disjoint on (E i))
  isOpen_center : IsOpen U
  isOpen_satellite : ∀ i, IsOpen (V i)
  isOpen_edge : ∀ i j, IsOpen (E i j)
  pathConnected_center : PathConnectedSpace U
  pathConnected_satellite : ∀ i, PathConnectedSpace (V i)
  pathConnected_edge : ∀ i j, PathConnectedSpace (E i j)
  preferred : κ
  centerPath : ∀ i j, Arrow center (Set.inclusion (edge_subset_center i j) (edgePt i j))
  satellitePath : ∀ i j, Arrow (satellitePt i) (Set.inclusion (edge_subset_satellite i j) (edgePt i j))

namespace StarCover
attribute [instance] pathConnected_center pathConnected_satellite pathConnected_edge

variable (P : StarCover ι κ X)

abbrev intoCenter (i j) := ContinuousMap.inclusion (P.edge_subset_center i j)

abbrev intoSatellite (i j) := ContinuousMap.inclusion (P.edge_subset_satellite i j)

abbrev basepoint := P.center.val

abbrev satelliteBasepoint (i) := (P.satellitePt i).val

def arm (i : ι) (j : κ) : Arrow P.basepoint (P.satelliteBasepoint i) :=
  (P.centerPath i j).map (inclusion P.U) ▷ ((P.satellitePath i j).map (inclusion (P.V i))).symm

include P in
lemma pathConnected : PathConnectedSpace X := by
  have join (x : X) : Joined P.basepoint x := by
    rcases P.cover x with hx | ⟨i,hi⟩
    · exact ⟨(PathConnectedSpace.somePath P.center ⟨x, hx⟩).map (inclusion P.U).continuous⟩
    have vv : Arrow P.basepoint x := P.arm i P.preferred ▷ Path.Homotopic.Quotient.map
      (Transport.chosenPath (P.satellitePt i) ⟨x, hi⟩) (inclusion (P.V i))
    exact ⟨(_root_.Quotient.out vv)⟩
  exact ⟨⟨P.basepoint⟩, fun x y => (join x).symm.trans (join y)⟩

abbrev CenterGroup := Loops P.U P.center

abbrev SatelliteGroup (i) := Loops (P.V i) (P.satellitePt i)

abbrev EdgeGroup (i j) := Loops (P.E i j) (P.edgePt i j)

def left (i j) : P.EdgeGroup i j →* P.CenterGroup :=
  inducedHom (P.intoCenter i j) (P.centerPath i j)

def right (i j) : P.EdgeGroup i j →* P.SatelliteGroup i :=
  inducedHom (P.intoSatellite i j) (P.satellitePath i j)

def fromU : P.CenterGroup →* Loops X P.basepoint := inducedHom (inclusion P.U) (.refl P.basepoint)

def fromV (i) : P.SatelliteGroup i →* Loops X P.basepoint :=
  inducedHom (inclusion (P.V i)) (P.arm i P.preferred)

lemma bridge_map {i j} {x y : P.E i j} (p : Arrow x y) :
    (p.map (P.intoSatellite i j)).map (inclusion (P.V i)) = (p.map (P.intoCenter i j)).map
      (inclusion P.U) := by
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]; rfl

def letter (i : ι) (j : κ) : Loops X P.basepoint := toLoop (P.arm i j ▷ (P.arm i P.preferred).symm)

@[simp] lemma preferred_letter_eq_one (i) : P.letter i P.preferred = 1 := by simp [letter]

/-! Agreement of transports on overlaps. -/

lemma unique_edge {i j j' x} (h : x ∈ P.E i j) (k : x ∈ P.E i j') : j = j' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_edges i e) h k

lemma unique_satellite {i i' x} (h : x ∈ P.V i) (k : x ∈ P.V i') : i = i' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_satellites e) h k

lemma overlap_path (p : C(I, X)) {i} (u : ∀ t, p t ∈ P.U) (v : ∀ t, p t ∈ P.V i) :
    ∃ j, ∀ t, p t ∈ P.E i j := by
  obtain ⟨j, h⟩ := P.cover_inter (u 0) (v 0)
  let W (j : κ) := p ⁻¹' P.E i j
  have e : (W j)ᶜ = ⋃ j' : {j' // j ≠ j'}, W j'.val := by
    ext x; constructor
    · intro hx
      obtain ⟨j', k⟩ := P.cover_inter (u x) (v x)
      have ht : j ≠ j' := by rintro rfl; exact hx k
      exact mem_iUnion.mpr ⟨⟨j', ht⟩, k⟩
    · intro hx y
      obtain ⟨j', ht⟩ := mem_iUnion.mp hx
      exact j'.property (P.unique_edge y ht)
  have cl : IsClopen (W j) := by
    refine ⟨isOpen_compl_iff.mp ?_, (P.isOpen_edge _ _).preimage p.continuous⟩
    rw [e]; exact isOpen_iUnion (fun _ => (P.isOpen_edge _ _).preimage p.continuous)
  have eq := cl.eq_univ (show (W j).Nonempty from ⟨0, h⟩)
  exact ⟨j, fun t => show t ∈ W j from eq.symm ▸ Set.mem_univ _⟩

/-- The pullbacks of the two transports to each overlap agree on all paths. -/
def AgreeOnEdges (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) : Prop :=
  ∀ i j, S.pull (P.intoCenter i j) = (T i).pull (P.intoSatellite i j)

def piece : Option ι → Set X
  | none => P.U
  | some i => P.V i

def pieceTransport (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) :
    ∀ i : Option ι, Transport (P.piece i) G
  | none => S
  | some i => T i

lemma agreeOnOverlaps (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G)
    (w : P.AgreeOnEdges S T) :
    AgreeOnOverlaps (P.pieceTransport S T) := by
  have st (i : ι) {a b : P.U} {c d : P.V i} (p : Path a b) (q : Path c d)
      (h : ∀ t, (p t).val = (q t).val) : S.path p = (T i).path q := by
    let R := p.map (inclusion P.U).continuous
    have hv (t : I) : R.toContinuousMap t ∈ P.V i := by
      change (p t).val ∈ _; rw [h]; exact (q t).property
    obtain ⟨j, hj⟩ := P.overlap_path R.toContinuousMap (fun t => (p t).property) hv
    let r := restrictPath R (P.E i j) hj
    calc
      S.path p = (S.pull (P.intoCenter i j)).path r := by
        rw [Transport.path_pull]; apply S.path_congr; intro; rfl
      _ = (T i).path q := by
        rw [w, Transport.path_pull]; apply (T i).path_congr; intro t; exact Subtype.ext (h t)
  rintro (_ | i) (_ | j) a b c d p q h
  · apply S.path_congr; exact fun t => Subtype.ext (h t)
  · exact st j p q h
  · exact (st i q p (fun t => (h t).symm)).symm
  · have eq : i = j := P.unique_satellite (show (p 0).val ∈ P.V i from (p 0).property) (by
      rw [h]; exact (q 0).property)
    subst j
    apply (T i).path_congr; exact fun t => Subtype.ext (h t)

lemma descentData (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) (w : P.AgreeOnEdges S T) :
    DescentData (P.pieceTransport S T) where
  isOpen i := by cases i; exacts [P.isOpen_center, P.isOpen_satellite _]
  cover x := (P.cover x).elim (fun h => ⟨none, h⟩) (by rintro ⟨i, hi⟩; exact ⟨some i, hi⟩)
  agree := P.agreeOnOverlaps S T w

lemma transports_agree (S T : Transport X G)
    (u : S.pull (inclusion P.U) = T.pull (inclusion P.U))
    (v : ∀ i, S.pull (inclusion (P.V i)) = T.pull (inclusion (P.V i))) : S = T := by
  let U := T.pull (inclusion P.U); let V (i : ι) := T.pull (inclusion (P.V i))
  have w : P.AgreeOnEdges U V := by
    intro i j; apply Transport.ext; intro _ _ p; exact congrArg _ (P.bridge_map p).symm
  apply (P.descentData _ _ w).descent.unique
  · intro i; cases i; exacts [u, v _]
  · rintro (_ | i) <;> rfl

end StarCover

end

end OAI.Topology.VanKampen

namespace OAI.Topology.VanKampen.StarCover

noncomputable section

open Set
open MulAut (conj)
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G]
variable (P : StarCover ι κ X)

lemma inducedHom_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (T : Transport Y G) (f : C(X, Y)) (a : Arrow y (f x)) (p : Loops X x) :
    T.loops y (inducedHom f a p) = conj (T.val a) ((T.pull f).loops x p) := by
  change T.val (a ▷ (ofLoop p).map f ▷ a.symm) = _
  rw [T.val_trans, T.val_trans, T.val_symm, ← mul_assoc]
  rfl

lemma fromU_val (T : Transport X G) (p : P.CenterGroup) : T.loops _ (P.fromU p) =
    (T.pull (inclusion P.U)).loops _ p := by
  unfold fromU
  erw [inducedHom_val, T.val_id]
  simp

lemma fromV_val (T : Transport X G) (i) (p : P.SatelliteGroup i) : T.loops _ (P.fromV i p) =
    conj (T.val (P.arm i P.preferred)) ((T.pull (inclusion (P.V i))).loops _ p) :=
  inducedHom_val ..

lemma arm_val (T : Transport X G) (i j) : T.val (P.arm i j) =
    (T.pull (inclusion P.U)).val (P.centerPath i j) * ((T.pull (inclusion (P.V i))).val
        (P.satellitePath i j))⁻¹ := by
  unfold arm
  erw [T.val_trans, T.val_symm]
  rfl

lemma letter_val (T : Transport X G) (i j) : T.loops _ (P.letter i j) =
    T.val (P.arm i j) * (T.val (P.arm i P.preferred))⁻¹ := by simp [letter]

lemma pull_overlap (T : Transport X G) (i j) :
    ((T.pull (inclusion P.U)).pull (P.intoCenter i j)) = ((T.pull (inclusion (P.V i))).pull
        (P.intoSatellite i j)) := by
  rw [← T.pull_comp, ← T.pull_comp]; rfl

private lemma exists_gauge_extension (i) (K : ∀ j, P.E i j → G) :
    ∃ k : P.V i → G, ∀ j, k ∘ P.intoSatellite i j = K j := by
  classical
  suffices ∀ x : P.V i, ∃ k : G, ∀ j (w : P.E i j), (P.intoSatellite i j) w = x → k = K j w by
    choose k hk using this
    exact ⟨k, fun j => funext fun x => hk _ j x rfl⟩
  intro x
  by_cases h : ∃ j, x.val ∈ P.E i j
  · obtain ⟨j, h⟩ := h
    refine ⟨K j ⟨x.val, h⟩, fun j' w e => ?_⟩
    subst x
    obtain rfl : j = j' := P.unique_edge h w.property
    rfl
  · exact ⟨1, fun j w e => (h ⟨j, e ▸ w.property⟩).elim⟩

variable {P}

/-- Compatibility of group homomorphisms and cycle generators on overlaps. -/
def Compatible (P : StarCover ι κ X) (f : P.CenterGroup →* G) (g : ∀ i, P.SatelliteGroup i →* G)
    (l : ι → κ → G) :=
  (∀ i, l i P.preferred = 1) ∧ ∀ i j p, f (P.left i j p) = conj (l i j) (g i (P.right i j p))

/-- Main extension argument. Assumes the based data on the open cover. -/
private lemma exists_transport {S : Transport P.U G} {T : ∀ i, Transport (P.V i) G}
    {l : ι → κ → G} (h : P.Compatible (S.loops P.center) (fun i => (T i).loops (P.satellitePt i))
        l) :
    ∃ R : Transport X G,
      (R.loops P.basepoint).comp P.fromU = S.loops P.center ∧
      (∀ i, (R.loops P.basepoint).comp (P.fromV i) = (T i).loops (P.satellitePt i)) ∧
      ∀ i j, R.loops P.basepoint (P.letter i j) = l i j := by
  classical
  let b (i : ι) (j : κ) := (S.val (P.centerPath i j))⁻¹ * l i j * (T i).val (P.satellitePath i j)
  have gaugeable (i j) :
      ∃ k, S.pull (P.intoCenter i j) = ((T i).pull (P.intoSatellite i j)).gauge k ∧
      k (P.edgePt i j) = b i j := by
    apply Transport.exists_gauge
    intro p
    have hh : conj (S.val (P.centerPath i j)) ((S.pull (P.intoCenter i j)).loops _ (toLoop p)) =
        conj (l i j) (conj ((T i).val (P.satellitePath i j)) (((T i).pull (P.intoSatellite i j)).loops _ (toLoop p))) :=
      (inducedHom_val ..).symm.trans ((h.2 i j (toLoop p)).trans (congrArg _ (inducedHom_val ..)))

    simp only [Transport.loops_apply, ofLoop_toLoop, MulAut.conj_apply] at hh
    let A := S.val (P.centerPath i j)
    calc
      _ = A⁻¹ * (S.val (P.centerPath i j) * (S.pull (P.intoCenter i j)).val p * (S.val (P.centerPath i j))⁻¹) * A := by
        unfold A; group
      _ = _ := by rw [hh]; dsimp only [b,A]; group
  choose K HK ek using gaugeable
  choose k hk using fun i => P.exists_gauge_extension i (K i)
  let A (i : ι) := (T i).gauge (k i)
  have w : P.AgreeOnEdges S A := by
    intro i j; rw [HK]; unfold A; rw [Transport.pull_gauge, hk]
  obtain ⟨R, hR, -⟩ := (P.descentData _ _ w).descent
  have hu : R.pull (inclusion P.U) = S := hR none
  have hv : ∀ i, R.pull (inclusion (P.V i)) = A i := fun i => hR (some i)
  have val (i j) : R.val (P.arm i j) = l i j * (k i (P.satellitePt i))⁻¹ := by
    rw [P.arm_val, hu, hv]
    have eq : k i (Set.inclusion (P.edge_subset_satellite i j) (P.edgePt i j)) = b i j :=
      (congrFun (hk i j) (P.edgePt i j)).trans (ek i j)
    rw [show (A i).val (P.satellitePath i j) = _ from Transport.gauge_val (T i) (k i)
        (P.satellitePath i j), eq]
    unfold b; group
  have preferred (i) : R.val (P.arm i P.preferred) = (k i (P.satellitePt i))⁻¹ := by rw [val,h.1,one_mul]
  refine ⟨R, ?_, ?_, ?_⟩
  · ext; rw [MonoidHom.comp_apply, P.fromU_val, hu]
  · intro i; ext p; rw [MonoidHom.comp_apply, P.fromV_val, hv, preferred]; simp [A, mul_assoc]
  · intro i j; rw [P.letter_val, preferred, val]; group

lemma exists_lift {f : P.CenterGroup →* G} {g : ∀ i, P.SatelliteGroup i →* G} {l : ι → κ → G}
    (h : P.Compatible f g l) :
    ∃ F : Loops X P.basepoint →* G,
      F.comp P.fromU = f ∧ (∀ i, F.comp (P.fromV i) = g i) ∧ ∀ i j, F (P.letter i j) = l i j := by
  obtain ⟨R, hr, hg, hl⟩ :=
    exists_transport (S := Transport.ofLoops f) (T := fun i => Transport.ofLoops (g i))
    (l := l) (by simpa only [Transport.loops_ofLoops] using h)
  exact ⟨_, by simpa only [Transport.loops_ofLoops] using hr,
    fun i => by simpa only [Transport.loops_ofLoops] using hg i, hl⟩

omit [Group G] in
private lemma exists_global_gauge {U : P.U → G} {V : ∀ i, P.V i → G}
    (h : ∀ i j, U ∘ P.intoCenter i j = V i ∘ P.intoSatellite i j) :
    ∃ k : X → G, U = k ∘ inclusion P.U ∧ ∀ i, V i = k ∘ inclusion (P.V i) := by
  suffices ∀ x : X, ∃ k : G, (∀ u, inclusion P.U u = x → U u = k) ∧
      ∀ i v, inclusion (P.V i) v = x → V i v = k by
    choose k hu hv using this
    exact ⟨k, funext (fun x => hu _ x rfl), fun i => funext (fun x => hv _ i x rfl)⟩
  intro x
  classical
  by_cases hx : x ∈ P.U
  · refine ⟨U ⟨x, hx⟩, ?_, fun i v hv => ?_⟩
    · rintro u rfl; rfl
    · subst x
      obtain ⟨j, hj⟩ := P.cover_inter hx (show inclusion (P.V i) v ∈ P.V i from v.property)
      exact (congrFun (h i j) ⟨_, hj⟩).symm
  · obtain ⟨i, hi⟩ := (P.cover x).resolve_left hx
    refine ⟨V i ⟨x, hi⟩, ?_, ?_⟩
    · rintro u rfl; exact (hx u.property).elim
    rintro k v rfl
    obtain rfl : i = k := P.unique_satellite hi v.property
    rfl

private lemma loops_eq_of_local {S T : Transport X G}
    (u : (T.loops P.basepoint).comp P.fromU = (S.loops P.basepoint).comp P.fromU)
    (v : ∀ i, (T.loops P.basepoint).comp (P.fromV i) = (S.loops P.basepoint).comp (P.fromV i))
    (l : ∀ i j, T.loops P.basepoint (P.letter i j) = S.loops P.basepoint (P.letter i j)) :
    T.loops P.basepoint = S.loops P.basepoint := by
  classical
  obtain ⟨U, hU, eU⟩ :
      ∃ U, T.pull (inclusion P.U) = (S.pull (inclusion P.U)).gauge U ∧ U P.center = 1 := by
    apply Transport.exists_gauge
    intro p
    have h := DFunLike.congr_fun u (toLoop p)
    simp only [MonoidHom.comp_apply, P.fromU_val] at h
    simpa only [one_mul, inv_one, mul_one, Transport.loops_apply, ofLoop_toLoop] using h
  let r (i : ι) := P.arm i P.preferred
  let b (i : ι) := (T.val (r i))⁻¹ * S.val (r i)
  have localV (i) : ∃ k, T.pull (inclusion (P.V i)) = (S.pull (inclusion (P.V i))).gauge k ∧
      k (P.satellitePt i) = b i := by
    apply Transport.exists_gauge
    intro p
    have h := DFunLike.congr_fun (v i) (toLoop p)
    simp only [MonoidHom.comp_apply, P.fromV_val, Transport.loops_apply,
      ofLoop_toLoop, MulAut.conj_apply] at h
    calc
      _ = (T.val (r i))⁻¹ * (T.val (P.arm i P.preferred) * (T.pull (inclusion (P.V i))).val p *
          (T.val (P.arm i P.preferred))⁻¹) * T.val (r i) := by dsimp only [r]; group
      _ = _ := by rw [h]; dsimp only [b,r]; group
  choose V hV eV using localV
  have common (i j) : U ∘ P.intoCenter i j = V i ∘ P.intoSatellite i j := by
    apply Transport.gauge_unique ((S.pull (inclusion P.U)).pull (P.intoCenter i j)) (P.edgePt i j)
    · let p := P.centerPath i j; let q := P.satellitePath i j
      let u' := Set.inclusion (P.edge_subset_center i j) (P.edgePt i j)
      let v' := Set.inclusion (P.edge_subset_satellite i j) (P.edgePt i j)
      let x := (S.pull (inclusion P.U)).val p
      let y := (S.pull (inclusion (P.V i))).val q
      have hs : S.val (P.arm i j) = x * y⁻¹ := P.arm_val S i j
      have ht : T.val (P.arm i j) = x * (U u')⁻¹ * (b i * y * (V i v')⁻¹)⁻¹ := by
        rw [P.arm_val, hU, hV]; simp only [Transport.gauge_val, eU, eV, one_mul]; rfl
      have e := l i j
      rw [P.letter_val, P.letter_val] at e

      have g : x * (U u')⁻¹ * (b i * y * (V i v')⁻¹)⁻¹ = x * y⁻¹ * (b i)⁻¹ := by
        calc
          _ = T.val (P.arm i j) * (T.val (P.arm i P.preferred))⁻¹ * T.val (r i) := by
            rw [← ht]; dsimp only [r]; group
          _ = _ := by rw [e,hs]; dsimp only [b,r]; group
      change U u' = V i v'
      have gg := congrArg (fun z => U u' * x⁻¹ * z * b i * y) g
      group at gg
      exact gg.symm
    · rw [← Transport.pull_gauge, ← hU, P.pull_overlap, hV,
        Transport.pull_gauge, P.pull_overlap S]
  obtain ⟨k, uk, vk⟩ := exists_global_gauge common
  have ho : k P.basepoint = 1 := by rw [uk] at eU; exact eU
  have hh : T = S.gauge k := by
    apply P.transports_agree
    · rw [hU, Transport.pull_gauge, uk]
    · intro i; rw [hV, Transport.pull_gauge, vk]
  ext p; rw [hh]; simp [ho]

/-- A representation of the fundamental group in any group is determined by the restrictions and
the values on the cycles `letter`. -/
theorem unique_lift {F L : Loops X P.basepoint →* G} (u : F.comp P.fromU = L.comp P.fromU)
    (v : ∀ i, F.comp (P.fromV i) = L.comp (P.fromV i))
    (l : ∀ i j, F (P.letter i j) = L (P.letter i j)) : F = L := by
  have := P.pathConnected
  rw [← Transport.loops_ofLoops F, ← Transport.loops_ofLoops L] at *
  exact loops_eq_of_local u v l

end

end OAI.Topology.VanKampen.StarCover
