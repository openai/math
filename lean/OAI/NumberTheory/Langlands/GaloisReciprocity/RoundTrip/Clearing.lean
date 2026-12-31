module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ride
public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Ghost
import OAI.NumberTheory.Langlands.GaloisReciprocity.SplitPair
import OAI.NumberTheory.Langlands.WeavePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Vertical clearing of ghosts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter Blend
open scoped Topology
variable {I : Type} {L : ℝ} {t : Terrain}

namespace Dust
variable {R : Arith} {A : R.Bundle}

/-- Approximation at a degree threshold. -/
def Near (A : R.Bundle) (x : A.Cut) (ε c : ℝ) :=
  ∃ y, dist x y ≤ ε ∧ c ≤ A.d y

lemma Near.mono {x ε c d} (h : Near A x ε c) (le : d ≤ c) : Near A x ε d :=
  h.imp fun _ p => ⟨p.1,(EReal.coe_le_coe le).trans p.2⟩

lemma near [R.IsDense] (x : A.Cut) {ε} (h : 0 < ε) : ∃ c, Near A x ε c := by
  obtain ⟨y,⟨u,e⟩,lt⟩ := Metric.mem_closure_iff.mp (A.dense x) ε h
  exact ⟨_,y,lt.le,le_iSup₂ (f := fun u _ => (R.deg u.obj : EReal)) u e⟩

lemma clear [R.Coherent] (n : A.Neutral) {x}
    (h : ∀ ε c, 0 < ε → c < 0 → Near A x ε c) : A.Clear x := by
  refine (n.nonpos x).eq_of_not_lt fun lt => ?_
  obtain ⟨c,hc,hn⟩ := EReal.exists_between_coe_real lt
  obtain ⟨ε,he,b⟩ := Metric.eventually_nhds_iff.mp (Arith.Coherent.usc A x _ hc)
  obtain ⟨y,d,g⟩ := h (ε/2) c (by positivity) (by exact_mod_cast hn)
  exact g.not_gt (b (by rw [dist_comm]; linarith))

end Dust
open Dust

lemma const {m : Mix I} (hm : m.mass = 1) (c : ℝ) : m.has (fun _ => c) c := by
  simpa only [hm,one_mul] using m.const c

section Warp
variable {R : I → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {w : Warp M} {A : Bundles R} {A' : S.Bundle}
  {T : ∀ i, ETape (P i) L} {V : ETape Q L}

lemma dust (h : w.Good) (hm : M.mix.mass = 1) {u : M.ticket A A'} {x x'}
    (hx : w.cut u x x') {ε c}
    (b : ∀ᶠ i in M.mix.support, Near (A i) (x i) ε (c * M.lens.k)) :
    Near A' x' ε c := by
  choose! y d g using fun i (p : Near (A i) (x i) ε (c * M.lens.k)) => p
  have le := b.mono g
  obtain ⟨y',e⟩ := h.tight u (M.tight_of_d y le)
  refine ⟨y', M.mix.le (h.dist hx e) (const hm _) (b.mono d), h.cut_le e (const hm _) le⟩

def Carries (w : Warp M) (e : M.Route T V) (g : ∀ i, Ghost (T i)) (q : Ghost V) : Prop :=
  ∀ a (ha : 0 ≤ a), w.cut (e.tape ha)
    (fun i => (g i).piece (M.lens.width a)) (q.piece a)

def Smooth (l : Filter I) (g : ∀ i, Ghost (T i)) : Prop :=
  ∀ a, 0 ≤ a → ∀ ε, 0 < ε → ∃ c,
    ∀ᶠ i in l, Near ((T i).T a) ((g i).piece a) ε c

lemma carry (h : w.Good) (hm : M.mix.mass = 1) (hb : M.lens.b = 1)
    (e : M.Route T V) (g : ∀ i, Ghost (T i)) {r} (hr : ∀ i, (g i).size = r)
    (sm : Smooth M.mix.support g) :
    ∃ q : Ghost V, q.size = r ∧ Carries w e g q := by
  have ne (a) (ha : 0 ≤ a) := h.tight (e.tape ha)
    (r := fun i => (g i).piece (M.lens.width a)) (sm _ (M.lens.width_nonneg ha))
  choose! q hq using ne
  refine ⟨⟨q,r,?_,?_,?_⟩,rfl,hq⟩
  · intro a ha
    refine (h.rank (hq a ha)).unique ((const hm _).congr' fun i => ?_)
    rw [(g i).rank (M.lens.width_nonneg ha), hr, M.lens.width_eq, hb, one_mul]
  · intro B a lt
    have ha := B.mass_pos.le.trans lt.le
    unfold ETape.evG
    rw [e.ev B ha]
    refine (h.rank (h.pull _ _ (hq a ha))).unique ((const hm _).congr' fun i => ?_)
    have l : (M.lens.box B).mass < M.lens.width a := by rw [Lens.mass]; exact M.lens.width_lt lt
    rw [← ETape.evG, (g i).slot _ l, hr, Lens.mass, Lens.width_eq, hb, one_mul]
  · intro p a b ha le
    unfold ETape.radTG
    rw [e.radT p ha (ha.trans le)]
    exact h.le (h.push _ _ (hq b (ha.trans le))) (hq a ha) (Eventually.of_forall fun i =>
      (g i).rad p (M.lens.width_nonneg ha) (M.lens.width_mono le))

lemma hear (h : w.Good) (hb : M.lens.b = 1)
    {e : M.Route T V} {g q} (c : Carries w e g q)
    {x : ∀ i, Glyph t (T i)} {y : Glyph t V} (d : Weaves w e x y) (B : t.Frame L) :
    M.mix.has (fun i => (g i).listen (x i) (M.lens.frame B)) (q.listen y B) := by
  let a := B.val.mass + 1
  have ha : 0 ≤ a := add_nonneg B.val.mass_pos.le zero_le_one
  have hp : w.cut (e.slot B a)
      (fun i => ((T i).evG _ _).pull ((g i).piece _)) ((V.evG B a).pull (q.piece a)) := by
    unfold ETape.evG
    rw [e.ev B ha]
    exact h.pull _ _ (c a ha)
  simp only [Ghost.listen, div_eq_mul_inv]
  refine ((h.rank (h.inf (d B a) hp)).mul _).congr' fun i => ?_
  have mass : (M.lens.frame B).val.mass = B.val.mass := by
    change (M.lens.box B.val).mass = _
    rw [Lens.mass, Lens.width_eq, hb, one_mul]
  rw [mass, Lens.width_eq, hb, one_mul]
  rfl

end Warp

variable {f : Fixture L} {σ : Roster}
  {v : I → Venue f} {v₀ v' : Venue f}

def fee (x : Film v' σ t) (g : Ghost x.T) (a ε c : ℝ) :=
  Near (x.T.T a) (g.piece a) ε c

variable [FitKit]

lemma refined {x : Film v' σ t} (h : x.Hot) {a} (z : σ.V a) : (x.g.glyph z).Refined := by
  have hz := h.pure z
  have ht := FitKit.array v'.B x.T x.valid a
  exact ⟨hz, fun q B _ _ e => by
    rw [← hz.stable q trivial trivial e]
    exact (ht.radG_iso q B e).monic.pull_push _, hz.splice_eq ht⟩

lemma carryFilm (hL : t.L ≤ L) (x : ∀ i, Film (v i) σ t) {S}
    (h : ∀ i, (x i).Hot) (hu : ∀ i, (x i).mass = 1)
    (hs : ∀ i, S ⊆ (x i).Record) (hf : Roster.Funded S)
    (r : Ride (fun i => (x i).T) v'.B.P) (hm : r.M.mix.mass = 1)
    (hb : r.M.lens.b = 1) :
    ∃ y : Film v' σ t, y.Hot ∧ y.mass = 1 ∧ S ⊆ y.Record ∧
      ∀ (g : ∀ i, Ghost (x i).T) (u : ℝ), (∀ i, (g i).size = u) → Smooth r.M.mix.support g →
        ∃ q : Ghost y.T, q.size = u ∧
          (∀ z B, r.M.mix.has (fun i => listen (x i) (g i) z (r.M.lens.frame B))
            (listen y q z B)) ∧
          (∀ a ε c, 0 ≤ a → (∀ᶠ i in r.M.mix.support, fee (x i) (g i) a ε (c * r.M.lens.k)) →
             fee y q a ε c) := by
  have hw : SameWeight r.M := fun p => Eventually.of_forall fun i =>
    ((x i).valid.places.weight trivial).trans (r.valid.places.weight (p := p) trivial).symm
  have hk : ∀ᶠ i in r.M.mix.support, (x i).T.mult ∈ Set.Icc 0 1 :=
    Eventually.of_forall fun i => ⟨(x i).pos.le,(hu i).le⟩
  have hc : Colorfast r.M (fun i => (x i).g) := .of_warm _
    (fun z => Eventually.of_forall fun i => refined (h i) z)
    (by
      intro _ z ε hε
      obtain ⟨c,hc⟩ := hf z ε hε
      exact ⟨c,Eventually.of_forall fun i => hs i hc⟩)
    (Eventually.of_forall h)
  obtain ⟨k,w⟩ := Wash.exists_wash hL r.good r.spins r.route hk hc
  refine ⟨⟨_,k,r.valid⟩,w.warm r.good hk (fun a _ e => (r.valid.neutral e).array a) hc,
    r.route.mult.unique ((const hm _).congr' fun i => ?_),
    fun _ p => w.record r.good hw hk (Eventually.of_forall fun i => hs i p), ?_⟩
  · rw [hb, mul_one]; exact (hu i).symm
  intro g u hg sm
  obtain ⟨q,s,c⟩ := carry r.good hm hb (r.route.array r.spins Mat.one) g hg sm
  refine ⟨q,s,fun z => hear r.good hb c (w.glyph z), fun a ε d ha b =>
    dust r.good hm (c a ha) ?_⟩
  rw [Lens.width_eq, hb, one_mul]
  exact b

variable [RideAPI]

def altitude (n : ℕ) : Lens := .vertical ⟨Real.exp n, Real.exp_pos _⟩

lemma rise (hL : t.L ≤ L) (v : Venue f) (n : ℕ) :
    ∃ v' : Venue f, ∀ {σ} (x : Film v σ t), x.Hot → x.mass = 1 →
      ∃ y : Film v' σ t, y.Hot ∧ y.mass = 1 ∧ x.Record ⊆ y.Record ∧
        ∀ g : Ghost x.T,
          ∃ q : Ghost y.T, q.size = g.size ∧
            (∀ z B, listen y q z B = listen x g z ((altitude n).frame B)) ∧
            (∀ a ε c, 0 ≤ a → fee x g a ε (c * Real.exp n) → fee y q a ε c) := by
  obtain ⟨v',s⟩ := RideAPI.zoom v (altitude n)
  refine ⟨v',fun x hx hu => ?_⟩
  obtain ⟨r,e,m⟩ := s x.T x.valid
  obtain ⟨y,hy,h1,p,hg⟩ := carryFilm (v' := v') hL (fun _ => x) (fun _ => hx) (fun _ => hu)
    (fun _ => le_rfl) (x.funded hx) r m (by rw [e.lens]; rfl)
  rw [e.lens] at hg
  refine ⟨y,hy,h1,p,fun g => ?_⟩
  have sm : Smooth r.M.mix.support (fun _ => g) := by
    intro a _ ε hε
    obtain ⟨c,hc⟩ := near (g.piece a) hε
    exact ⟨c,Eventually.of_forall fun _ => hc⟩
  obtain ⟨q,size,d,c⟩ := hg _ _ (fun _ => rfl) sm
  exact ⟨q,size,fun z B => (d z B).unique (const m _),
    fun _ _ _ ha b => c _ _ _ ha (Eventually.of_forall fun _ => b)⟩

abbrev seqU := UFrame.omega

omit [FitKit] [RideAPI] in
lemma disperse (x : Film v₀ σ t) (g : Ghost x.T) (a) {ε c}
    (he : 0 < ε) (hc : c < 0) : ∀ᶠ n : ℕ in seqU.f, fee x g a ε (c * Real.exp n) := by
  obtain ⟨d,hd⟩ := near (g.piece a) he
  have h : Tendsto (fun n : ℕ => Real.exp n) seqU.f atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (d/c))] with n hn
  exact hd.mono ((div_le_iff_of_neg' hc).mp hn)

lemma replay (hL : t.L ≤ L) (v : Venue f) :
    ∃ v' : Venue f, ∀ {σ} (x : Film v σ t), x.Hot → x.mass = 1 →
      ∃ y : Film v' σ t, y.Hot ∧ y.mass = 1 ∧ x.Record ⊆ y.Record ∧ Clears x y := by
  choose w a using rise hL v
  obtain ⟨v',b⟩ := RideAPI.limit seqU w
  refine ⟨v',fun x hx hu => ?_⟩
  choose z h u p e using fun n => a n x hx hu
  obtain ⟨r,l⟩ := b (fun n => (z n).T) (fun n => (z n).valid) u
  have m : r.M.mix.mass = 1 := by
    have k := l.value (r.M.mix.const 1)
    rw [mul_one] at k
    exact tendsto_nhds_unique k tendsto_const_nhds
  obtain ⟨y,hy,h1,py,key⟩ := carryFilm (v' := v') hL z h u p (x.funded hx) r m
    (by rw [l.lens]; rfl)
  rw [l.lens,l.support] at key
  refine ⟨y,hy,h1,py,seqU.ultra,fun n => (altitude n).frame,fun n B => ?_,fun g => ?_⟩
  · change B.val.band.shift (Real.log (Real.exp n)) = _
    rw [Real.log_exp]
  choose q size hear pay using fun n => e n g
  have near (a) (ha : 0 ≤ a) {ε c} (he : 0 < ε) (hc : c < 0) :
      ∀ᶠ n in seqU.f, fee (z n) (q n) a ε c :=
    (disperse x g a he hc).mono fun n => pay n a ε c ha
  obtain ⟨g',-,mix,d⟩ := key q _ size
    (fun a ha _ he => ⟨-1,near a ha he (by norm_num)⟩)
  refine ⟨g',fun a ha => clear (y.valid.neutral ha) (fun _ c he hc => d a _ c ha ?_), ?_⟩
  · exact near a ha he (mul_neg_of_neg_of_pos hc one_pos)
  intro B j
  exact (l.value (mix j B)).congr fun n => hear n j B

public theorem clearing (s : League f t) (hL : t.L ≤ L) : Clearing s := by
  intro v hv σ x hx hu
  obtain ⟨w,k⟩ := replay hL v
  obtain ⟨y,h⟩ := k x hx hu
  refine ⟨w,y,Replay.member ?_ hv,h⟩
  intro _ z hz
  obtain ⟨z',hz',p,u,-⟩ := s.studio.amplify z hz one_pos
  obtain ⟨j,hj,-,q,-⟩ := k z' hz' u
  exact ⟨j,hj,p.trans q⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
