module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lights
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.SettlementTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Residents

/-!
# Countable pole detectors as station tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : Statute M C}
  {r : Station I l y} {a : Badges} {v : Viewport U}
  {P : Surface (U.Sky (r.poses a)) A}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {L : EPicR M.special.gd} {N : Layout l y a.slots}

local notation "Wd" => s.ward r U a w hv L
local notation "In" => r.Inlet U a (w.side hv)
local notation "Ab" => r.Abroad U a
local notation "Owl" => w.roll r a hv C (ordinary l B)
local notation "Portion" => fun state => w.wharf r a hv rfl C (ordinary l B) state N v P


variable [HaveLandings]


set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma Watcher.Sailing.lights
    (sa : w.Sailing r a v C N δ)
    {T ω} (sale : Sale (patch := (l.setting B).plaques) T ω)
    {h : Sticker (l.setting B).plaques C.Strings} (cap : Capped h.atD)
    (lc : ∀ x, IsLocallyConstant fun z => h z x)
    (state : Sounding)
    (D : Set (U.Sky (r.poses a))) (fee : U.Sky (r.poses a) → ℝ)
    (d₀ : ℝ)
    (hyp : ∀ (b : Bill C.Strings (l.setting B).D (Poster l B)),
      (ordinary l B).Honest b.toPacket → (ordinary l B).Prime b.toPacket →
      ∀ R ≥ d₀, 0 < R →
      ∀ x ∈ (w.stand hv N b).sky r a v (R • 1),
        x ∈ D ∧ (∀ c, (∀ z ∈ b.sel, h.atD z b.x = c) → c ≤ fee x)) :
    ∃ ts, Set.Countable ts ∧ (∀ t ∈ ts, Test.Sound v D fee t) ∧
    ∀ {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] (P),
      Treasurer (A := A) r a v P → P.Rich ((Owl state).country U) →
      (w.wharf r a hv rfl C (ordinary l B) state N v P).TollLaw (pier T) h.atD 0 1 →
      ∀ x : A,
        (∀ t ∈ ts, P.Covers x (t.b.sky r a v (t.R • 1)) (fun _ => t.fee)) →
        (Owl state).Strikes P x h.atD := by
  obtain ⟨H,hH⟩ := cap
  obtain ⟨tests,large,means⟩ := sticker_tests _ lc
  obtain ⟨s,count,ok,lights⟩ :=
    (ordinaryTame.looped (one_smul _) sale.openForSale.sellable large).lights
      (le_max_left 0 H) (factor r a a.slots) 1 d₀
  have single (i : s) : ∃ c, ∀ z ∈ i.val.1.sel, h.atD z i.val.1.x = c := by
    obtain ⟨_,_,_,pure,z,hz⟩ := ok _ _ i.property
    exact ⟨_,fun _ hd => means _ _ _ fun _ hm => pure.2 _ hm _ hd z hz⟩
  choose c hc using single
  let build (i : s) : Test r a := ⟨w.stand hv N i.val.1,i.val.2,c i⟩
  have := count.to_subtype
  refine ⟨range build,countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨large,pos,hon,pure,_⟩ := ok _ _ i.property
    have here := hyp _ hon pure.1 _ large pos
    exact ⟨pos,w.good _ sa.active _,w.staffed _ sa.active sa.valid rfl _,
      N.goodCone.wing_smul pos sa.active.wing,
      fun _ m => (here _ m).1,
      fun _ m => (here _ m).2 _ (hc i)⟩
  intro A _ _ _ _ P tre rich law x pay
  refine lights.strikes (tre.bankable sa.active sa.sees) rich
    (fun _ _ => (hH ..).trans (le_max_right ..)) le_rfl law
    (Registry.strikes_free le_rfl) ?_
  intro b R m z hz _
  have eq : h.atD z b.x = c ⟨_,m⟩ := hc ⟨_,m⟩ z hz
  rw [eq]
  exact pay (build ⟨_,m⟩) ⟨_,rfl⟩


variable [HaveLayout]

variable (r a v w hv s L)

lemma dawn (D) (sound : w.Sound r U a hv D) (d) :
    let h := (Wd).fee d
    ∃ ts, Set.Countable ts ∧ (∀ t ∈ ts, Test.Sound v D h t) ∧
    ∀ {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P},
      s.Warrant r a v (A := A) P w hv L → Detects v P D h ts := by
  dsimp only
  by_cases trivial : s.Proper ∧ r.Valid U a ∧ w.view.Sees r.v0 C ∧
      Tendsto v.width U.f (𝓝 1)
  case neg =>
    refine ⟨∅,countable_empty,by simp,?_⟩
    intro _ _ _ _ _ _ h
    obtain ⟨_,_,k⟩ := h.eligible
    exact (trivial ⟨h.proper,k.valid,k.sees,k.width⟩).elim
  obtain ⟨p,va,hc,width⟩ := trivial
  obtain ⟨_,act⟩ := activeLayout va
  have sa : w.Sailing r a v C _ _ :=
    ⟨va,hc,act,half_pos one_pos,width.eventually (le_mem_nhds (half_lt_self one_pos))⟩
  obtain ⟨J,wk,big⟩ := p.cushion (L - M.cl d)
  obtain ⟨_,sale,all⟩ := p.all J wk 1 one_pos
  obtain ⟨D₀,_,sub⟩ := sound.below
  obtain ⟨c,post⟩ := p.regular d
  obtain ⟨ts,count,test,detect⟩ := sa.lights (w := w) (hv := hv) sale
    (p.cap d) (p.lc d) .ord D ((Wd).fee d) (max c D₀ / (1/2)) (by
      intro b hon prime R large rp x hx
      have depth := (div_le_iff₀' (half_pos one_pos)).mp large
      refine ⟨sub (sa.below hon prime rp hx ((le_max_right ..).trans depth)), ?_⟩
      intro k price
      obtain ⟨_,here⟩ := sa.resident hon prime rp hx
      refine ge_of_tendsto (p.fee_tends ..) (here.mono ?_)
      rintro _ ⟨_,_,_,hz,rfl,close⟩
      apply le_of_eq
      rw [← price _ hz]
      exact (post.plateau _ ((le_max_left ..).trans depth) _ _ _ close).symm)
  refine ⟨ts,count,test,?_⟩
  intro _ _ _ _ _ _ h x pay
  obtain ⟨_,hf,k⟩ := h.eligible
  have law := p.validates hf k.cash act sale one_pos
    (all _ _ hf d 0 1 one_pos (by rwa [one_smul]))
  rw [p.post_zero] at law
  exact ((p.deal .ord ..).mp
    (detect _ k.toTreasurer (by rw [owl_in]; exact h.richIn) law x pay)).subdomain sound.sub


lemma dawn_long (H : ℝ) :
    ∃ ts, Set.Countable ts ∧ (∀ t ∈ ts, Test.Sound v Ab (fun _ => H) t) ∧
    ∀ {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] {P},
      s.LongWarrant r a v (A := A) P w hv L →
      Detects v P Ab (fun _ => H) ts := by
  rcases le_or_gt H 0 with np|high
  · refine ⟨∅,countable_empty,by simp,?_⟩
    intro _ _ _ _ _ P _ _ _
    exact P.covers_free (fun _ _ => np)
  by_cases trivial : s.Proper ∧ s.Long ∧ r.Valid U a ∧ w.view.Sees r.v0 C ∧
      Tendsto v.width U.f atTop
  case neg =>
    refine ⟨∅,countable_empty,by simp,?_⟩
    intro _ _ _ _ _ _ h
    obtain ⟨_,_,k⟩ := h.eligible
    exact (trivial ⟨h.proper,h.long,k.valid,k.sees,k.width⟩).elim
  obtain ⟨p,long,va,hc,width⟩ := trivial
  obtain ⟨_,act⟩ := activeLayout va
  have sa : w.Sailing r a v C _ _ :=
    ⟨va,hc,act,one_pos,width.eventually (eventually_ge_atTop _)⟩
  obtain ⟨J,wk,big⟩ := p.cushion L
  obtain ⟨_,sale,all⟩ := long.long J wk 1 one_pos
  obtain ⟨ts,count,test,detect⟩ := sa.lights (hv := hv) sale
    (h := fun _ _ => H) (.const H) (fun _ => IsLocallyConstant.const H)
    .deep Ab (fun _ => H) 0 (by
      intro b hon prime R _ rp x hx
      refine ⟨sa.abroad hon prime rp hx,?_⟩
      intro k price
      obtain ⟨_,here⟩ := sa.resident hon prime rp hx
      obtain ⟨_,_,_,_,hz,_⟩ := here.exists
      exact (price _ hz).ge)
  refine ⟨ts,count,test,?_⟩
  intro _ _ _ _ _ _ h x pay
  obtain ⟨_,hf,k⟩ := h.eligible
  have law := p.validates_long hf k.cash act sale (all _ _ hf big) high
  have strike := detect _ k.toTreasurer (by rw [owl_ab]; exact h.richAb) law x pay
  rw [← owl_ab (C := C) (hv := hv) (w := w), ← Registry.strikes_const]
  exact strike

lemma warrantLaw : WarrantLaw.{u,v} where
  settle _ _ _ _ _ _ _ := {
    upper h := h.settles
    long h := h.settles
    lights D ok d := dawn _ _ _ _ _ _ _ D ok d
    lights_long H := dawn_long _ _ _ _ _ _ _ H
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
