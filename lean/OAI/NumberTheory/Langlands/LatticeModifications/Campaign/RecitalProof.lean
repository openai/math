module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.SettlementTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Singing

/-!
# The recital law

To specialize the joint result to an ordinary gala, the remaining
issue is to invoice formal sticker prices from actual pose prices. Use
plateau to realize any requested site by a pose (in the current scene,
resp. transferred back to the limiting scene) with *exact* prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

universe v w x
open Filter _root_.Topology Set Sampling Wall AG

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type} {U : UFrame I}
  {Q : Shape (l.roster B)}
  (r : Station I l y) (v : Viewport U) {Z : Finset ℕ}
  (w : Watcher r.v Q) (hv : w.view.Views Z)
  (M : Layout l y Z)
  {N : Type w} {K : Type x} {A : K → Type v}
  [∀ k, Lattice (A k)] [∀ k, Ranked (A k)]
  [∀ k, Lowers (A k)] [∀ k, OrderBot (A k)]
  (q : Harvest.Score r.v Z N K A)
  (a : K → Badges) (ha : ∀ k, (a k).slots = Z)
  (P : ∀ k, Surface (U.Sky (r.poses (a k))) (A k))

lemma gap_lower_regular {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
    {x : X} (h : ∃ b, TailLE x ⊥ b) :
    Tendsto (fun ε => gap x (lower ε x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,tail⟩ := h
  have hi : Tendsto (fun ε => ε*b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x => x) (𝓝[>] 0) (𝓝 (0:ℝ)) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const b
  exact squeeze_zero' (.of_forall fun _ => gap_nonneg ..)
    (mem_of_superset self_mem_nhdsWithin fun _ e => tail_gap_lower tail e) hi

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Gala
variable {r v w hv M q a ha P} {C : Scene Q l.field} {O : Layer Q} {F₀ : Farm O}
  {s : Statute F₀ C} {J : EPicR F₀.special.gd}
  {L : K → EPicR F₀.special.gd} {d e : K → VDivR F₀.param}
  (Y : Gala r v w hv M q a ha P s J L d e)
include Y

lemma realize [Finite K] :
    ∀ᶠ i in U.f, ∀ z x, ∃ u, ∀ k, s.raw w hv (d k) i u = (s.post (d k)).atD z x := by
  obtain ⟨c,plat⟩ : ∃ c, ∀ k, (s.post (d k)).Plateau C.ball c := by
    refine Eventually.exists (f := atTop) (eventually_all.mpr fun k => ?_)
    obtain ⟨c,reg⟩ := Y.proper.regular (d k)
    exact (eventually_ge_atTop c).mono reg.plateau
  filter_upwards [Y.stage.active.ready,
    w.launch_cross hv Y.stage.lim Y.stage.sees c,
    w.back_cross hv Y.stage.lim Y.stage.sees c] with i ready launch back z x
  let u := (w.sees i).pose hv ready.complete (w.launch x i) z 1
  have label : w.label hv i u = z := (w.sees i).label_pose ..
  have str : w.strings hv i u = w.launch x i := (w.sees i).strings_pose ..
  have cross := back u
  rw [str] at cross
  refine ⟨u,fun k => ?_⟩
  rw [Statute.raw,label]
  exact plat k _ _ _ ((launch x).trans cross).near

variable [HaveLayout] [HaveLandings]

lemma backed (k : K) :
    let R := w.roll r (a k) (ha k ▸ hv) C (ordinary l B) .ord
    (P k).Rich (R.country U) ∧
      q.hi k = R.bid (P k) (s.post (d k)).atD ∧
      q.dust k = R.bid (P k) (s.post (e k)).atD := by
  have war := Y.warrant k
  dsimp
  rw [owl_in,Y.proper.bid_in (L := L k) war.richIn,
    Y.proper.bid_in (L := L k) war.richIn,
    ← war.settled (w.home ..)]
  exact ⟨war.richIn, Y.pair k⟩

omit [HaveLayout] [HaveLandings] in
lemma supply (δ : ℝ) (dp : 0 < δ) :
    ∃ T, Sale (C := C) (patch := (l.setting B).plaques) T (q.budget + δ) ∧
      ∀ k, (w.wharf r (a k) hv (ha k) C (ordinary l B) .ord M v (P k)).TollLaw
        (pier T) (s.post (d k)).atD (s.post (e k)).atD (q.ap k + δ) := by
  obtain ⟨T,sale,all⟩ := Y.proper.all J Y.weak (q.budget + δ - s.gross J)
    (by linarith [Y.budget])
  rw [add_sub_cancel] at sale
  refine ⟨T,sale,fun k => ?_⟩
  obtain ⟨_,hf,vital⟩ := (Y.warrant k).eligible
  cases ha k
  exact (Y.proper.validates hf vital.cash Y.stage.active sale (Y.ap k)
    (all _ _ hf _ _ _ (Y.ap k) (Y.covers k))).raise (le_add_of_nonneg_right dp.le)

lemma recital [Finite K] :
    Recital r v w hv M q a ha P (ordinary l B) (s.post ∘ d) (s.post ∘ e) where
  stage := Y.stage
  one := one_smul _
  finance k :=
    let ⟨_,_,vital⟩ := (Y.warrant k).eligible
    vital.toTreasurer
  thick := ⟨1/2,by norm_num, Y.unit.eventually (le_mem_nhds (by norm_num))⟩
  backed k := by
    obtain ⟨rich,h,g⟩ := Y.backed k
    rw [h,g]
    exact ⟨rich,Registry.strikes_bid rich (Y.proper.cap _),
      Registry.strikes_bid rich (Y.proper.cap _),le_sup_left⟩
  regular k := by
    obtain ⟨rich,h,_⟩ := Y.backed k
    rw [h]
    exact gap_lower_regular (Registry.bid_finite_tail rich (Y.proper.cap _))
  capped _ := Y.proper.cap _
  lc _ := Y.proper.lc _
  comparator _ := Y.proper.lc _
  plateau k :=
    let ⟨_,p⟩ := Y.proper.regular (d k)
    ⟨_,p.plateau _ le_rfl⟩
  ap k := (Y.ap k).le
  supply δ dp :=
    let ⟨_,sale,f⟩ := Y.supply δ dp
    ⟨_,sale.ball,_,_, ordinaryTame,sale.openForSale,f⟩
  invoice := by
    obtain ⟨tent,cap,get⟩ := Y.invoice
    obtain ⟨_,j,p⟩ := (get.and Y.realize).exists
    refine ⟨tent,cap, fun z _ x _ => ?_⟩
    obtain ⟨u,h⟩ := p z x
    obtain ⟨_,able,b⟩ := j u
    exact ⟨_,able, fun k => by rw [b,h]; exact ⟨le_max_left ..,fun _ => rfl⟩⟩

end Gala

theorem recitalLaw [HaveLayout] [HaveLandings] : RecitalLaw where
  house := by
    intros
    exact { recital := fun y => y.perform, gala := fun y => y.recital.perform }

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
