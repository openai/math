module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat.Coronet
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Liquor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pricing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock

/-!
# Basin wire: juice invariant between tickets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}


omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma breaks_key {K : Kit} {n n' : Marker}
    (before : K.Before n.word n'.word) (e : n.slots = n'.slots)
    (ne : n.slots.Nonempty) (high : n.low = false) :
    K.key n.addr < K.key n'.addr := by
  obtain ⟨_,h⟩ := ne
  have w := Marker.token_mem h
  have z := Marker.token_mem (e ▸ h : _ ∈ n'.slots)
  have b := before _ w _ z
  rw [Marker.score_of_mem _ w,Marker.score_of_mem _ z] at b
  rcases Prod.Lex.toLex_lt_toLex.mp b with h|h
  · exact h
  · cases low : n'.low <;> simp [low,high] at h

namespace Stay

variable {v : Stay h.plate U y}

lemma ticket {x A n} (t : Tier v.d v.g 3 x A n) (k k' : ℕ) (b : k' ≤ 3) :
    OrdMark (v.test k k') x A n := by
  refine ⟨⟨t.white,by cases t.width; exact ⟨‹_›,‹_›,‹_›,‹_›⟩,
    ⟨?_,t.allowed.fits⟩,?_,(t.drop b).gate,t.trim⟩,t.plain⟩
  · filter_upwards [v.kit,t.allowed.valid] with i hi ok
    change (v.test k k').K i = _ at hi
    rw [hi]
    exact ok
  · filter_upwards [v.kit,t.marked] with i hi ok
    change (v.test k k').K i = _ at hi
    rw [hi]
    exact ok


lemma early {x} (r : (v.test 2 3).Refills) (w : v.g.White x) :
    ∃ Y n, OrdMark (v.test 0 2) x Y n ∧ Sack.High (v.test 0 2) n ∧
      ∀ {A n'}, Tier v.d v.g 3 x A n' → ∀ᶠ i in U.f,
        (v.sta.K i).key (n i).addr < (v.sta.K i).key (n' i).addr := by
  obtain ⟨Y,spare,g,c⟩ := r x w.supports w.nonneg _ Buffered.empty
  let P (i : I) (n : Marker) :=
    (v.sta.K i).Marked (Y i) n ∧ n.For v.g ∧ n.addr.batch = 2 ∧
    Tokens.Steps (Y i \ n.word)
  let n i := Classical.epsilon (P i)
  have e : ∀ᶠ i in U.f, P i (n i) :=
    g.terms.mono fun _ h => Classical.epsilon_spec h.2
  refine ⟨Y,n,{ white := w
                width := ?_
                allowed := g.allowed
                marked := e.mono (fun _ h => ⟨h.1,h.2.1.1⟩)
                gate := e.mono (fun _ h _ => h.2.2.1.ge)
                trim := spare
                plain := g.terms.mono (fun _ h => h.1) },
            e.mono (fun _ h => h.2.1.2.1),?_⟩
  · refine ⟨w.supports,g.width.mono (fun _ h => h.symm ▸ w.supports),
      g.width.mono (fun _ h => h.ge), fun k ε pos => g.width.mono fun _ h => ?_⟩
    change _ ≤ x k + 0 + ε
    rw [h,add_zero]
    exact le_add_of_nonneg_right pos.le



  intro A n' t
  have l := ticket (v := v) t 2 3 le_rfl
  filter_upwards [c,e,l.marked,l.gate,l.allowed.valid] with i ci eq z gate a
  have ne : (n i).slots.Nonempty := eq.2.1.1.symm ▸ (v.nonempty.image _)
  exact breaks_key ((ci.2 _ z.2 (z.1.subset.trans a) gate).mono eq.1.subset le_rfl)
    (eq.2.1.1.trans z.2.symm) ne eq.2.1.2.1

end Stay

variable [Serre.Available.{0}] [OpenWater]
  {D : Daylight S} {c : Census} {v : Stay h.plate U y}
  {e : I → ℝ} {x : Qty}

lemma Permit.compare (a : Permit D c h)
    (ww : ∀ᶠ i in U.f, 1 ≤ e i)
    {Q : PIT.Plate (v.lamps e)} (sq : Squeeze (v.test 0 2) x x Q Q)
    {A A' n n'} (t : Tier v.d v.g 3 x A n) (t' : Tier v.d v.g 3 x A' n') :
    Tendsto (fun i => plateQuote v.sta ⊤ Q A n i - plateQuote v.sta ⊤ Q A' n' i)
      U.f (𝓝 0) := by
  obtain ⟨_,_,y,z,r⟩ := Stay.early (a.aboard v (by decide : 2 < 3) ww).refills t.white
  have k {A n} (u : Tier v.d v.g 3 x A n) :=
    Pricing.compare (a.aboard v (by decide : 0 < 2) ww) rfl
      (P := ⊤) .top sq y (Stay.ticket u _ _ (by decide)) y.trim u.trim (.inr ⟨z,.inr (r u)⟩)
  simpa using! (k t').sub (k t)


namespace Stay
omit [Serre.Available] [OpenWater]

lemma basin_ord {P Q : PIT.Plate (v.lamps e)} (le : ∀ i A, P i A ≤ Q i A) :
    OrdLE (v.test 0 2) x P Q := by
  intro A m _
  change Tendsto (plateQuote v.sta P Q A m) _ _
  apply tendsto_const_nhds.congr
  intro i
  rw [v.quote,gap,inf_eq_left.mpr (le ..),sub_self,zero_div]

lemma basin_sq {ι : Type} (g : ι → PIT.Plate (v.lamps e))
    (sq : ∀ k, Squeeze (v.test 0 2) x x (g k) (g k)) (L : Finset ι) :
    let P : PIT.Plate (v.lamps e) := fun i A => L.inf fun k => g k i A
    Squeeze (v.test 0 2) x x P P := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty]
    exact .top
  | @insert k L _ ih =>
    simp only [Finset.inf_insert]
    exact .inf
      (.mono (basin_ord fun _ _ => inf_le_left) (sq k) (basin_ord fun _ _ => le_rfl))
      (.mono (basin_ord fun _ _ => inf_le_right) ih (basin_ord fun _ _ => le_rfl))
end Stay

lemma Permit.juice_diff [SprintKit] [PrintedKit]
    (P : Permit D c h) (coat : Coat D h)
    {j : ℕ} {M : Type} [Fintype M] {a z : ℚ}
    {φ : M → Fleck (fun i => (v.T i).venue) j}
    (morn : ∀ k, Morning D U v.T v.g (φ k) a)
    (live : XP.Live v.g a x z) (pos : 0 < z)
    (ww : ∀ᶠ i in U.f, 1 ≤ e i)
    {A A' n n'} (t : Tier v.d v.g 3 x A n) (t' : Tier v.d v.g 3 x A' n') :
    Tendsto (fun i => juice m v.T φ z e i (v.letters A' i) -
      juice m v.T φ z e i (v.letters A i)) U.f (𝓝 0) := by
  have sq : Squeeze (v.test 0 2) x x (v.basin φ z e) (v.basin φ z e) :=
    Stay.basin_sq _ (fun k =>
      ((coat.seal P (morn k) ww 0).stretch x z live x live.white le_rfl).2 false) _
  have s := ((P.basin_quote morn live pos ww t).add (P.compare ww sq t' t)).sub
    (P.basin_quote morn live pos ww t')
  rw [add_zero,sub_zero] at s
  exact s.congr fun _ => by ring

end OAI.NumberTheory.Langlands.LatticeModifications.KH
