module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Cased
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Labels for linked tickets and for spacing

A side marker for the meaning of contact offers.
If one tests whether a link exists after relabeling the samples,
one may always keep the left representative unchanged. The new right
representative is automatically in anchored tiers (uniform over linked
samples with left tier fixed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Set

open MGL FieldSetup Scope Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} [HaveLocale]

lemma link_window {q : l.Quake} {x y : q.Pair} {w t g}
    (h : x.Link y w t g) (f : l.Window) (hf : f.1 = 1) :
    (x.window f).Link (y.window f) w t g := by
  obtain ⟨e,c⟩ := Pair.link_iff.mp h
  apply Pair.link_iff.mpr
  refine ⟨?_,fun i => (c.1 i).smul (.refl ..), c.2⟩
  let := l.action
  have ok := l.geometry_OK
  change y.label = l.geometry.shift x.label g at e
  change l.geometry.view y.label f = l.geometry.shift (l.geometry.view x.label f) g
  rw [e, ← ok.as_shift, ← ok.as_shift, ok.act, ok.act]
  congr 1
  ext <;> simp [hf]

def Berth (n : ℕ) {q : l.Quake} (x : q.Pair) :=
  x.Tier n ∧ x.Anchored ((n : ℝ)+1)⁻¹ n

lemma berth_of_link (l : S.Scope p) {a : S.QuakeShape} (ord : a.Ordinary)
    {w : S.clock.Panel → ℝ} (h : S.clock.Native p (a.order false) w)
    {t : ℝ} (ht : 0 < t)
    {G : Set (Offset S.n F)} (cp : IsCompact G) (n : ℕ) :
    ∃ m ≥ n, ∀ z (x y : Quake.Pair (l := l) ⟨a,z⟩),
      Berth n x → ∀ g ∈ G, x.Link y w t g → Berth m y := by
  let := l.action
  obtain ⟨b,hb⟩ := S.levels.exists_superset_of_isCompact
    (((S.levels.isCompact n).prod cp).image l.geometry_OK.continuous_shift)
  let speed := (a.arr false).boxSpeed p w
  have : Nonempty ((a.arr false).profile.BoxIdx) := ⟨.inl 0⟩
  obtain ⟨k,hk⟩ := Finite.exists_min speed
  have pos : 0 < speed k := ((a.arr false).boxSpeed_fast p.2.pos h).pos k
  obtain ⟨u,hu⟩ := exists_nat_one_div_lt (mul_pos pos ht)
  let m := max n (max b u)
  have le : n ≤ m := le_max_left ..
  let d := ((m : ℝ)+1)⁻¹
  have hd : d ≤ ((n : ℝ)+1)⁻¹ := by unfold d; gcongr
  have low : d ≤ speed k * t := by
    unfold d
    rw [← one_div]
    refine le_trans ?_ hu.le
    gcongr
    exact le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨m, le, ?_⟩
  rintro z x y ⟨bx, ax⟩ g mem link
  obtain ⟨e,c⟩ := Pair.link_iff.mp link
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]
    exact S.levels.subset (by omega : b ≤ m) (hb ⟨(x.label,g),⟨bx.label,mem⟩,rfl⟩)
  · exact y.alsoBounded ((c.stringBounded_iff h ht).mp ((bx.mono le).bound _))
  · have syn : Tags.String.Synch d (x.string false) (y.string false) :=
      (Tags.String.Box.link c).mono fun i => low.trans
        (mul_le_mul_of_nonneg_right (hk i) ht.le)
    have old := ax.mono hd le false
    intro s
    have same := ordinary_pair ord y s false
    constructor
    · intro i
      rw [same.lat i (Fin.cast (congrArg Nat.succ (word_length_eq ..)) i) rfl]
      obtain ⟨r,hr,t⟩ := old.1 (Fin.cast (congrArg Nat.succ (word_length_eq ..)) i)
      exact ⟨r,hr,(syn.lat _).symm.trans t⟩
    · intro i
      rw [same.aux]
      obtain ⟨r,hr,t⟩ := old.2 i
      exact ⟨r,hr,(syn.aux i).symm.trans t⟩

section

open AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

/- A compact subgroup to request spacing on a vertex. Bound as in PatchRadio. -/
omit [HaveLocale] in
lemma spacing_group (G : Wall.Ground)
    (x : Coset G.n G.E (WittVector G.p G.k) (Laurent G.p G.k)) :
    ∃ K : Subgroup G.J, IsCompact (K : Set G.J) ∧
      ∀ j : G.J, J.gauge j • x = x → j ∈ K := by
  let H : Subgroup G.J :=
    (MulAction.stabilizer _ x).comap J.gauge
  refine ⟨H.topologicalClosure, ?_, fun j e => H.le_topologicalClosure e⟩
  obtain ⟨f,hf⟩ := Coset.mk_surjective x
  obtain ⟨m,hm⟩ := Gauge.exists_bounded f
  apply (J.compact_bounded (m+0+m)).closure_of_subset
  intro j hj
  have e : x = J.gauge j • x := Eq.symm hj
  rw [← hf] at e
  have h : (f⁻¹ * (J.gauge j * f)).Bounded 0 := by
    change Coset.mk _ f = Coset.mk _ (J.gauge j * f) at e
    obtain ⟨a,ha⟩ := Coset.mk_eq_mk.mp e
    exact Gauge.bounded_zero_iff.mpr ⟨a,eq_inv_mul_iff_mul_eq.mpr ha⟩
  simpa using (hm.mul h).mul hm.inv

end

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
