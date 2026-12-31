module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShellLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderCut
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CastGate
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CastCurve
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ticket

/-! # Running a show at the stock widths -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps.Show
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

variable {K : Registry H r}

variable {ξ ε : ℝ} {L : Lamps K P Z ξ}
    {cr : Y.Crest ct} {b e : ℝ} (A : L.Show W cr b)
    {w : Vec d ℝ} {T : K.ribbon.I → Stock.Detect F.K d}

lemma reached (shop : Workshop W ct P Z L.bank L.cone ℓ m u)
    (hw : w ∈ L.Ω) (le : b ≤ e)
    (E : K.ribbon.I → Set R.JAll) (meet : ∀ i, (K.ticket i).Meets ℓ (E i))
    (y : Glimpse L.bank ct W ℓ) (low : u y.site < m) (tight : (glass ..).Tight w y) :
    ∃ i, ∃ g ∈ E i, g ∈ (K.ticket i).occ ℓ ∧
      ∃ n, (L.c i).deck.At w n ∧ W.near e (g • A.seat i n) y.site := by
  have mark : point (ct.root ℓ y.framed y.v).pt ⊥ ∈ (H.step d).set := by
    obtain ⟨p,_,f,m,r⟩ := y.see
    let x : Rider W ct ℓ p := ⟨_,_,_,y.has,shop.root (shop.loc.located y.has low)
      (ct.red ..),f,m⟩

    exact x.mark K.proper (L.level w hw) (by
      change ∀ i, p.sight f i ≤ _
      rw [r]
      exact tight.pass)
  obtain ⟨i,j,f,h,q⟩ := K.meets _ mark
  obtain ⟨g,ge,go,f,h,q⟩ := (K.issue i).meets (meet i) _ (ct.event ..) j f h q
  exact ⟨i,g,ge,go,(A.cast i).catch_light shop (L.lit i).bright (L.inBank i)
    (by rwa [L.shell]) (L.level w hw) low tight g h q le⟩

lemma ready [Soundness R] (atr : Atrium H) (rings : Rings r H.line)
    (hw : w ∈ L.Ω) (vg : ∀ i, VG F.K (w i)) (le : b ≤ e) (pos : 0 < ξ)
    (con : A.Consonant w e T) :
    L.stock.Ready Shell.Curve w b e T
      (W.outlet cr s₀ Z (price H.line)) A.seat ξ := by
  have event (i) (ℓ) (g) (h : g ∈ (K.ticket i).occ ℓ) :
      MulOpposite.op g • ℓ ∈ (K.lamp i).root.event r :=
    ((K.lamp i).root.mem_event_smul ..).mp (((K.issue i).mem_occ ..).mp h)
  refine ⟨fun _ _ h => A.world.mono h le, ?_,
    fun i _ _ hg _ hx => (A.cast i).safe (event i _ _ hg) hx.1, ?_⟩
  · intro i g x y hx hy h
    have n := A.world.smul (con i x y hx hy h) g
    have E := A.world.equiv e
    exact Set.ext fun _ => ⟨E.trans (E.symm n),E.trans n⟩

  intro ℓ m u tape low
  change W.Tape cr s₀ Z (price H.line) ℓ m u at tape
  have shop : Workshop W ct P Z L.bank L.cone ℓ m u :=
    ⟨L.desk,A.world,A.compat,tape.loc⟩
  let F := profile L.bank ct W ℓ u m
  obtain ⟨stress,acc⟩ := Soundness.sound atr rings L.axles L.pulsed shop A.correct tape
  change Stress _ _ F at stress
  have wd := L.level w hw
  obtain ⟨x,low⟩ := low
  have shallow : F w ≤ (⨅ x, u x) + ξ / 2 := by
    have : Nonempty X := ⟨x⟩
    obtain ⟨s,p,h,sξ⟩ := L.shallow w hw
    refine (stress.bound ?_ wd.mem s p (by simpa using h)).trans
      (add_le_add (le_ciInf shop.lower_zero) sξ)
    exact L.cone.origin.mem
  have below : F w < m := by
    linarith only [shallow,ciInf_le shop.loc.below x,low,pos]
  refine ⟨F,tape.loc.below,shallow,?_,?_,
    fun i _ hg _ hn _ hx => (A.cast i).read shop (L.inBank _) (event i _ _ hg) hn hx,
    fun i _ hg _ hn _ hx => (A.cast i).probe tape (event i _ _ hg) hn.1 le hx _⟩
  · intro i y hy b hb g
    change y ∈ (L.c i).deck.Ω at hy
    rw [L.shell] at hy
    have h := stress.bound (L.level _ hy).mem wd.mem _ (neg_nonneg.mpr hb)
      (fun i => by linarith only [g i])
    change H.q * _ ≤ _
    linarith only [h]

  intro E meet δ pos
  obtain ⟨y,t,h⟩ := acc w wd vg (min (F w + δ) m)
    (lt_min (lt_add_of_pos_right _ pos) below) (min_le_right ..)
  obtain ⟨near,l⟩ := lt_min_iff.mp h
  obtain ⟨i,g,p,q,n,s,h⟩ := A.reached shop hw le E meet y l t
  exact ⟨i,g,p,q,n,s,_,h,near⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps.Show
