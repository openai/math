module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.District.Enough

/-!
Invocation of KH width upgrade and cross-receipt clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

variable {g : Rise l Unit} {a : District g} {D : Daylight S} {H : Legend.Patch l}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}
  {d : Deck U} {j : ℕ} {F' f : Face} {K : Set S.clock.Color}
  {x : Qty} {b : ℚ} {A : I → Tokens} {n : I → Marker}

section

omit [Serre.Available]

lemma Campaign.upper_univ (hc : Campaign a D H d T F' f j K)
    (up : FinUp D o l) (tp : Temperate o D H)
    {q : ℚ} (pq : 0 < q) (cap : q ≤ 4*a.rate K)
    (tier : Tier d f 3 x A n) (live : XP.Live f q x b) (pos : 0 < b)
    {M : Type} [Fintype M] (s : M → Sprig g) (earns : ∀ m, Earns a.toll (s m))
    (morning : ∀ m, Morning D U T f ((s m).fleck T j) q)
    (k : M → ∀ i, o.Cuts S (glyph d A i))
    (wax : ∀ m, WaxYears d T ((s m).fleck T j) b (k m)) :
    a.Balanced U T b (fun i => Finset.univ.sup fun m => k m i) := by
  apply up (R := fun x => a.rent x b) hc.fitting hc.sub hc.host.slots
    (hc.host.ord hc.sound.ordinary) morning _
    (tp hc s q b earns morning pq cap pos) hc.under hc.covers live pos tier k wax
  obtain ⟨_,_,sh⟩ := hc.sound.hasVenue
  exact (sh.pays hc.host.belt 1).cont.comp (continuous_id.prodMk continuous_const)

lemma Campaign.upper (hc : Campaign a D H d T F' f j K)
    (up : FinUp D o l) (tp : Temperate o D H)
    {q : ℚ} (pq : 0 < q) (cap : q ≤ 4*a.rate K)
    (tier : Tier d f 3 x A n) (live : XP.Live f q x b) (pos : 0 < b)
    {M : Type} (s : M → Sprig g) (earns : ∀ m, Earns a.toll (s m))
    (morning : ∀ m, Morning D U T f ((s m).fleck T j) q)
    (k : M → ∀ i, o.Cuts S (glyph d A i))
    (wax : ∀ m, WaxYears d T ((s m).fleck T j) b (k m)) (R : Finset M) :
    a.Balanced U T b (fun i => R.sup fun m => k m i) := by
  convert hc.upper_univ up tp pq cap tier live pos (fun m : R => s m)
    (fun _ => earns _) (fun _ => morning _) (fun m => k m) (fun _ => wax _) using 1
  funext i
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    exact Finset.le_sup (f := fun m : R => k m i) (Finset.mem_univ ⟨m,hm⟩)
  · exact Finset.sup_le fun m _ => Finset.le_sup (f := fun m => k m i) m.property

lemma bonded (up : FinUp D o l) (tp : Temperate o D H) : Bonded o D H := by
  intro g a I U y d T F' f j K hc M s cut x b A n tier live pos
  have p := hc.sound.pos K
  have pq : 0 < 4*a.rate K := by positivity
  exact hc.upper up tp pq le_rfl tier live pos s.mint
    (s.earns cut) (hc.morning cut pq (by linarith))

end

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma tier_down {batch batch'} (t : Tier d f batch x A n) (le : batch' ≤ batch) :
    Tier d f batch' x A n :=
  ⟨⟨t.white,⟨t.width.supports,t.width.current,t.width.le,t.width.upper⟩,t.allowed,
    t.marked,t.gate.mono (fun _ h hf => le.trans (h hf)),t.trim⟩, t.plain⟩

theorem ahead_three (up : FinUp D o l) (tp : Temperate o D H)
    (ab : Abundant o D H)
    {a' : District g} {F'' K'} {v v' : I → Ribbon o S}
    (hc : Campaign a D H d T F' f j K) (pay : a.Paid d T f j K v)
    (hc' : Campaign a' D H d T F'' f j K') (pay' : a'.Paid d T f j K' v')
    (mono : ∀ z : ℝ, 0 < z → a.toll z ≤ a'.toll z)
    (live : XP.Live f (a.rate K) x b) (live' : XP.Live f (a'.rate K') x b)
    (t : Tier d f 3 x A n) :
    Tendsto (fun i => gap (v i b (glyph d A i)) (v' i b (glyph d A i)) /
      (T i).unit B.gears (glyph d A i)) U.f (𝓝 0) := by
  rcases live.nonneg.eq_or_lt with hb | hb
  · subst b
    simp only [pay.1,pay'.1,gap_self,zero_div]
    exact tendsto_const_nhds
  obtain ⟨M,s,k,cut,h⟩ := pay.redeemed ab hc
  obtain ⟨M',s',k',cut',h'⟩ := pay'.redeemed ab hc'
  have r := h t live hb
  have r' := h' t live' hb
  apply r.enough.compare r'.enough
  intro R R'

  let m := Sum.elim s.mint s'.mint
  let k₀ := Sum.elim
    (fun c i => k c i b (glyph d A i))
    (fun c i => k' c i b (glyph d A i))
  let q := min (a.rate K) (a'.rate K')
  have p := hc.sound.pos K
  have p' := hc'.sound.pos K'
  have pq : 0 < q := lt_min p p'
  have lq : XP.Live f q x b := by
    dsimp [q]
    rcases min_choice (a.rate K) (a'.rate K') with e|e <;> rwa [e]
  have ql : q ≤ a.rate K := min_le_left ..
  have qr : q ≤ a'.rate K' := min_le_right ..
  have ear (c) : Earns a'.toll (m c) := by
    cases c with
    | inl c => exact fun _ hd _ hx => (s.earns cut c _ hd _ hx).trans (mono _ hd _)
    | inr c => exact s'.earns cut' c
  have mo (c) : Morning D U T f ((m c).fleck T j) q := by
    cases c with
    | inl c => exact hc.morning cut pq (by linarith) c
    | inr c => exact hc'.morning cut' pq (by linarith) c
  have wx (c) : WaxYears d T ((m c).fleck T j) b (k₀ c) := by
    cases c with
    | inl c => exact r.wax c
    | inr c => exact r'.wax c
  have z := hc'.upper up tp pq (by linarith) t lq hb m ear mo k₀ wx (R.disjSum R')
  simp only [Finset.sup_disjSum] at z
  exact z

theorem shrine (up : FinUp D o l) (tp : Temperate o D H)
    (ab : Abundant o D H) : Shrine o D H := by
  constructor
  · intro g a I U y d T F' f j K v hc pay P gall sh
    exact ⟨hc.holds sh, pay.fief ab hc sh⟩
  intro g a a' I U y d T F' F'' f j K K' v v' x b hc pay hc' pay' mono live live'
  refine ⟨fun _ => pay.1, fun _ => pay'.1, ?_⟩
  intro A n tier
  exact ahead_three up tp ab hc pay hc' pay' mono live live' (tier_down tier (by decide))

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
