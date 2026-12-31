module

public import OAI.NumberTheory.Langlands.Plaques.Stone
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
import OAI.NumberTheory.Langlands.Imprint
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoColor

/-!
Shelling an offset footprint in unary setting.

First allow a compact open subgroup K and blurring.
Then use coloring by the larger compact subgroup B,
splitting this tube into finitely many plaques independent
for B ∖ K.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Topology.Langlands

open MGL Plaques MulOpposite

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}
  [HaveLocale]

theorem shells (a : l.geometry.Foot)
    {K B : Subgroup (l.roster Unit).JAll}
    (hK : IsCO K) (hB : IsCompact (B : Set (l.roster Unit).JAll)) (le : K ≤ B) :
    letI := (l.setting Unit).action
    ∃ n, ∃ U : Fin n → Set (l.setting Unit).D,
      (∀ i, U i ∈ (l.setting Unit).plaques.large ∧
        Fixed K (U i) ∧ Independent ((B : Set (l.roster Unit).JAll) \ (K : Set (l.roster Unit).JAll)) (U i)) ∧
      (∀ d ∈ a.trace, ∃ i, (fun _ => d) ∈ U i) ∧
      (∀ i (j : (l.roster Unit).JAll) d, op j • (fun _ => d) ∈ U i →
        ∃ k ∈ K, ∃ v, l.view d (1, (j * k) (), v) ∈ a.trace) := by
  let := l.action
  let := (l.setting Unit).action
  let G := l.geometry.pi Unit
  have h : G.OK := l.geometry_OK.pi Unit
  let f : G.Foot := ⟨fun _ => a.base, a.mask.functionUnit⟩

  obtain ⟨n,V,v,-,full⟩ := h.colorable_compact hK B hB le
  refine ⟨n,fun i => f.tube K ∩ V i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨large, fixed, indep⟩ := v i
    refine ⟨(h.matches.large _).mpr
      ((h.small_tube hK f).toLarge.inter ((h.matches.large _).mp large)), ?_, ?_⟩
    · intro j hj
      rw [Set.preimage_inter,h.fixed_tube f K j hj,fixed j hj]
    · intro j hj
      exact (indep j hj).mono Set.inter_subset_right
        (Set.preimage_mono Set.inter_subset_right)
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, (fun _ => d) ∈ V i := by
      rw [← Set.mem_iUnion,full]; trivial
    obtain ⟨t,ht,rfl⟩ := hd
    exact ⟨i,h.trace_subset f K ⟨fun _ => t,ht,rfl⟩, hi⟩
  · intro i j d hd
    obtain ⟨k,hk,_,⟨t,ht,rfl⟩,v,e⟩ := (h.tube_iff_blur f _).mp hd.1
    rw [← mul_smul, ← op_mul] at e
    refine ⟨k,hk,v (),t (),ht,?_⟩
    change _ = l.geometry.blur (op ((j*k) ()) • l.geometry.shift d 1) _
    rw [l.geometry_OK.shift_one]
    exact congrFun e.symm ()

theorem diagram_window (l : S.Scope q)
    (d : AutoSpace S.n F) (j : (l.roster Unit).JAll) (v : l.geometry.V) :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.diagram (fun _ => l.view d (1,j (),v)) =
      op j • (l.setting Unit).plaques.diagram (fun _ => d) := by
  let := l.action
  let := (l.setting Unit).action
  let G := l.geometry.pi Unit
  have h : G.OK := l.geometry_OK.pi Unit
  rw [← diagram_smul]
  apply Subtype.ext
  funext s
  have e : (fun _ : Unit => l.view d (1,j (),v)) =
      G.blur (op j • (fun _ => d)) (fun _ => v) := by
    change (fun _ => l.geometry.blur (op (j ()) • l.geometry.shift d 1) v) = _
    rw [l.geometry_OK.shift_one]
    rfl
  have hs : G.Large s.val := (h.matches.large _).mp s.property
  change G.plaques.profile _ _ = G.plaques.profile _ _
  simp only [profile,decide_eq_decide]
  rw [e]
  exact hs.mem_blur ..

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
