module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Comb.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelPoint
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Gauge on the cell
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Comb
open _root_.CategoryTheory AG Space Fix
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {X : Space k}
  (a : X ⟶ torus p k n E) (D F : E → Fin n → ℤ) (s : Step n E)

abbrev door := Grass (field a D s.factor) s.grRank
abbrev handle : door a D s ⟶ Grass (latSpace.red p k n s.factor) s.grRank :=
  Grass.pullback (start a D) _ _

def key : Fin n ↪ ℤ ×ₗ Fin n :=
  ⟨fun i => toLex ((F - D) s.factor i, i), fun _ _ h => congrArg (fun p => (ofLex p).2) h⟩

variable [PerfectLocal p X]

abbrev rib := ribbon a D s.factor
abbrev velvet (I : s.Idx) := (rib a D s).velvet (key D F s) (s.grSet I)
abbrev cell (I : s.Idx) : (velvet a D F s I).total ⟶ door a D s :=
  (rib a D s).chart (key D F s) (s.grSet_card I)

variable {a D F s} {I : s.Idx} {A : CommAlgCat.{0} k} [PerfectRing A p]

section
variable {x : door a D s A}
  (h : (rib a D s).Pivot (s.grSet I) x)
  (i : ↥(s.grSet I))

open Splitting

def kick (h : (rib a D s).Pivot (s.grSet I) x) (i : ↥(s.grSet I)) (j) :
    (rung a D s.factor j x.base).Red →ₗ[A] (rung a D s.factor i x.base).Red :=
  if j = i then 0 else
    (bulb a D s.factor x.base i).symm.toLinearMap.comp ((h.entry i j).comp (bulb a D s.factor x.base j).toLinearMap)

lemma kicked (v) :
    h.coeff i (res a D s.factor x.base v) =
      bulb a D s.factor x.base i (crumb v i + ∑ j, kick h i j (crumb v j)) := by
  rw [total_res, map_sum, map_add, map_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.val)]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Columns.hit h.2 i _
  · conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.val),
      show kick h i i = 0 by rw [kick, ite_eq_left rfl], LinearMap.zero_apply, map_zero, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [kick, ite_eq_right (Finset.mem_erase.mp hj).1]
    exact ((bulb a D s.factor x.base i).apply_symm_apply _).symm

lemma kick_ne (j) (nz : kick h i j ≠ 0) :
    j ∉ s.grSet I ∧ h.entry i j ≠ 0 := by
  unfold kick at nz
  split at nz
  · simp at nz
  next w =>
    have e : h.entry i j ≠ 0 := fun l => nz (by erw [l, LinearMap.zero_comp, LinearMap.comp_zero])
    exact ⟨fun hj => e (LinearMap.ext fun _ => Columns.miss h.2 i hj (Ne.symm w) _), e⟩
end

omit [PerfectLocal p X] in
lemma test (c : chain p k [s] A) (q)
    (eq : (chain.panel ..).app c = q)
    (L H : Lat p n A) (eL : Lat.pt L = q.base s.factor) (eH : Lat.pt H = c.tgt s.factor)
    (v : L.sub) :
    v.val ∈ (shrinkBy s.grShift H).sub ↔ lat.residue eL v ∈ q.pt.kernel := by
  subst q
  obtain rfl := lat.lattice_eq eL
  obtain rfl := lat.lattice_eq eH
  exact (chain.panel_test ..).symm

def Opens (x : door a D s A) (c : Chain p [s] A) : Prop :=
  (chain.panel p k s).app c.pt = (handle a D s).app x

omit [PerfectLocal p X] in
lemma Opens.src {x : door a D s A} {c : Chain p [s] A} (h : Opens x c) :
    c.src = seed a D x.base :=
  Lats.pt_bijective.injective ((congrArg Grass.Point.base h).trans (seed_pt ..).symm)

lemma bent {x : door a D s A} {c : Chain p [s] A} (hc : Opens x c)
    (h : (rib a D s).Pivot (s.grSet I) x)
    (hg : ∀ (i : ↥(s.grSet I)) j, j ∉ s.grSet I → h.entry i j ≠ 0 → key D F s i < key D F s j) :
    Nonempty (Bent (fun j => rung a D s.factor j x.base) (s.grSet I) ((F - D) s.factor)
      (shrinkBy s.grShift (c.tgt s.factor))) := by
  have k := Lats.edge_iff.mp c.edge_single
  rw [hc.src] at k
  refine ⟨⟨k.1.le, kick h, ?_, ?_⟩⟩
  · intro i j nz
    obtain ⟨n, ne⟩ := kick_ne h i j nz
    exact ⟨n, Prod.Lex.monotone_fst _ _ (hg i j n ne).le⟩
  · intro v
    refine (test c.pt _ hc _ (c.tgt s.factor) (diag_pt a D s.factor x.base) rfl v).trans
      ((h.mem (res a D s.factor x.base v)).trans ?_)
    refine forall_congr' fun i => ?_
    rw [kicked h]
    exact (bulb a D s.factor x.base i).map_eq_zero_iff

abbrev updated (D : E → Fin n → ℤ) (s : Step n E) (I : s.Idx) :=
  D + s.delta I.1

variable (D F s)

omit [PerfectLocal p X] [Finite E] in
lemma straight {x : X A} {y : Lats p n E A} (hy : Lats.Edge s (seed a D x) y)
    (b : Bent (fun j => rung a D s.factor j x) (s.grSet I) ((F - D) s.factor)
      (shrinkBy s.grShift (y s.factor))) :
    ∃ g, Lats.gauge g y = seed a (updated D s I) x ∧ Lats.gauge g (seed a F x) = seed a F x := by
  classical
  obtain ⟨m, hm⟩ := MatUnit.aut.surjective b.shear
  let g (e : E) := if e = s.factor then m else 1
  have form := modify_split D (lines a x) s I
  refine ⟨g, funext fun e => ?_, funext fun e => ?_⟩
  · rw [seed, updated, ← form]
    unfold Lats.gauge
    by_cases h : e = s.factor
    · subst e
      erw [show g s.factor = m by simp [g], Lat.gauge, hm]
      have inj : Function.Injective (shrinkBy s.grShift (X := Lat p n A)) :=
        Function.LeftInverse.injective (g := shrinkBy (-s.grShift))
          (fun _ => by rw [← shrinkBy_add, neg_add_cancel, shrinkBy_zero])
      apply inj
      erw [Lats.modify_factor, ← Lat.transport_shrink]
      exact b.straight _
    · erw [show g e = 1 by simp [g, h], Lat.gauge_one, Lats.modify_other _ h]
      exact ((Lats.edge_iff.mp hy).2 e h).symm
  · unfold Lats.gauge
    by_cases h : e = s.factor
    · subst e
      have eq : seed a F x s.factor = Lat.diag
          (fun j => shrinkBy ((F - D) s.factor j) (rung a D s.factor j x)) := by
        unfold seed split rung twistLines
        congr 1
        funext j
        simp [← shrinkBy_add]
      rw [show g s.factor = m by simp [g], Lat.gauge, hm, eq]
      exact b.fixes_depth
    · rw [show g e = 1 by simp [g, h], Lat.gauge_one]

variable {D F s}

theorem swing (z : (velvet a D F s I).total A) :
    ∃ c g, Opens ((cell a D F s I).app z) c ∧
      Lats.gauge g c.tgt = seed a (updated D s I) z.1 ∧
      Lats.gauge g (seed a F z.1) = seed a F z.1 := by
  let x := (rib a D s).run (key D F s) (s.grSet_card I) z
  obtain ⟨c, hc⟩ := (chain.panel_bijective.surjective ((handle a D s).app x))
  obtain ⟨c, rfl⟩ := Chain.pt_bijective.surjective c
  change Opens x c at hc
  have h := (rib a D s).run_pivot (key D F s) (s.grSet_card I) z
  obtain ⟨b⟩ := bent (F := F) hc h (fun i j n ne => by
    by_contra w
    exact ne (((rib a D s).run_entry (key D F s) (s.grSet_card I) z i j n).trans
      (dite_eq_right (fun l => w l.2))))
  have k := c.edge_single
  rw [hc.src] at k
  obtain ⟨g, hg⟩ := straight D F s k b
  exact ⟨c, g, hc, hg⟩

omit [PerfectLocal p X] in
lemma Opens.unique {x : door a D s A} {c c' : Chain p [s] A}
    (h : Opens x c) (h' : Opens x c') : c = c' :=
  Chain.pt_bijective.injective (chain.panel_bijective.injective (h.trans h'.symm))

omit [PerfectLocal p X] in
lemma Opens.map {B : CommAlgCat.{0} k} [PerfectRing B p]
    {x : door a D s A} {c : Chain p [s] A} (h : Opens x c) (φ : A ⟶ B) :
    Opens ((door a D s).map φ x) (c.baseChange φ.hom.toRingHom) := by
  unfold Opens
  rw [Chain.pt_baseChange, (handle ..).naturality, (chain.panel ..).naturality, h]

omit [PerfectLocal p X] in
lemma seed_map {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (x) :
    seed a D (X.map φ x) = Lats.map φ.hom.toRingHom (seed a D x) :=
  Lats.pt_bijective.injective (by rw [Lats.pt_map, seed_pt, seed_pt, (start ..).naturality])

end OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Comb
