module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.LatchMeet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Bow

/-!
# Synchronized tiny perturbations from a bouquet
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

open Set Space

/-- A bow moving by a gate bounded above by ε. -/
structure Dart (B : Bunker S) (i : B.I) (L : B.Line i)
    (a g : B.Site → ℝ) (ε : ℝ) : Prop extends B.Bow i L a g where
  gate : B.Jamb i a
  small : ∀ s, a s ≤ ε

namespace Policy
variable (p : B.Policy) {L : B.Line i} {a d e : B.Site → ℝ} {ε η : ℝ}
include p

lemma dart_nick (ha : B.Jamb i a) (lo : ∀ s, a s ≤ ε)
    (w : L - B.toll i a ∈ (B.M i).special.gd.weak)
    {U} (n : B.Nick i (L - B.toll i a) U d e) (lo' : ∀ s, d s ≤ η) :
    B.Dart i L (a+d) e (ε+η) where
  has := ha.has.add n.blade.has
  jamb := n.guard
  weak := by rw [p.toll_add ha.has n.blade.has,← sub_sub]; exact n.weak p w
  still := by rw [p.toll_add ha.has n.blade.has,← sub_sub]; exact n.still p
  gate := p.jamb_add ha n.blade
  small s := add_le_add (lo s) (lo' s)

variable {n : ℕ} {α : Type*} [Finite α]

omit [Finite α] in
/-- A synchronized cover on special points implies one by gate
readings on every site, via coexistence of the opposite blades. -/
lemma guard_cover {L : Fin n → α → B.Line i}
    {U : Fin n → α → Set (B.M i).special.space.Pt} {d e : Fin n → α → B.Site → ℝ}
    (w : ∀ t k, B.Nick i (L t k) (U t k) (d t k) (e t k))
    (h : ∀ x, ∃ t, ∀ k, x ∈ U t k) (s) :
    ∃ t, ∀ k, 0 < e t k s := by
  by_contra! bad
  choose k hk using bad
  obtain ⟨x,hx⟩ := p.coexist (fun t => (w t (k t)).blade)
    (s := s) (fun t => by linarith [(w t (k t)).pos s,hk t])
  obtain ⟨t,g⟩ := h x
  exact disjoint_left.mp (w t (k t)).miss (hx t) (g (k t))

lemma darts [ChartDimAPI R.k] [GD.TileAPI R.k] [ProperDescent R.k]
    (hn : B.dim < n) (pos : 0 < ε) (P : α → B.Line i)
    (rat : ∀ k, RealCoeff.Rational (P k))
    (plus : ∀ k, P k ∈ (B.M i).special.gd.positive) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ a e : Fin n → α → B.Site → ℝ,
      (∀ t k, B.Dart j (EPicR.pull f.map (P k)) (a t k) (e t k) ε) ∧
      (∀ s, ∃ t, ∀ k, 0 < e t k s) := by
  have := p.neBot
  obtain ⟨j,⟨f,hf⟩,ev⟩ := ((B.eventually_below i).and (eventually_all.mpr
    fun k => p.eventually_shine (rat k) (plus k) (half_pos pos))).exists
  choose a ha lo w using fun k => ev k f hf
  have := (p.day j).chart.noetherian
  have := (p.day j).chart.quasiSober
  obtain ⟨U,v,cov⟩ := bouquet w (p.day j).short hn
  obtain ⟨l,⟨g,hg⟩,ev'⟩ := ((B.eventually_below j).and (eventually_all.mpr fun t =>
    eventually_all.mpr fun k => p.eventually_nick (v t k) (half_pos pos))).exists
  choose d e nick lo' using fun t k => ev' t k g hg
  refine ⟨l,_,p.comp hg hf,fun t k => a k + d t k,e,fun t k => ?_,
    p.guard_cover nick (fun x => cov (ptMap g.sp x))⟩
  have w' : EPicR.pull g.map (EPicR.pull f.map (P k) - B.toll j (a k))
      ∈ (B.M l).special.gd.weak :=
    GD.weak_pull g.map (GD.mem_weak_iff.mpr fun x => (w k).lit.weakAt (mem_univ x))
  have nick' := nick t k
  rw [map_sub,p.toll_pull hg (ha k).has] at w' nick'
  rw [lines_comp,← add_halves ε]
  exact p.dart_nick (p.jamb_above (ha k) (below hg)) (lo k) w' nick' (lo' t k)

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
