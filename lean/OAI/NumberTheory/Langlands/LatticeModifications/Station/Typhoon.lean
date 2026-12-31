module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Whirl
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gentle
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.StemPick
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Breach

/-!
# Forcing by stem tests

Combine whirl with finite-width contact to recover any generic failure
by a CM failure. Tests are allowed to use only a persistent menu in
each year, chosen before the lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands

open Gale Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {n : l.Nest}
  {I : Type} {J : I → Type} [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {r : Station (Sigma J) l (fun _ => n.shape)}
  {A : Badges} {c : Capsule (fun _ => C) (r.poses A)}

set_option autoImplicit false

private lemma barometer_climate (a : ℕ) (α : ℝ) (ha : 0 < α) {u : Sigma J}
    (inv : ∀ b j, c.cut u (b.remark j) = c.cut u b)
    (q : Sb (gen C (c.bundle u))) {H : ℝ} (hp : 0 < H)
    {b} (hb : r.Allows A a u b) (N : ℕ) :
    ClimateAt (c.barometer u H α q) (r.AllowsMark A N u) (1/16) a N b where
  nonneg _ := (c.scan_mem hp.le le_rfl ha).1
  invariant x j := by
    unfold Capsule.barometer Capsule.scan
    rw [show c.rainCost u H _ (x.remark j) = c.rainCost u H (genRed H q) x by
      ext
      rw [Capsule.rainCost,Capsule.rainCost,inv]]
  remark hx j := AllowsMark.remark hx j
  error := by constructor <;> norm_num
  tier := hb.tier
  admits e h := Allows.mark ⟨h,fun f hf => e ▸ hb.inside f hf⟩

set_option maxHeartbeats 800000 in
lemma typhoon [HaveLocale] (h : n.Ready)
    {U : UFrame I} {V : ∀ i, UFrame (J i)}
    {lens : I → MicroLens} (eq : ∀ u, r.lens u = lens u.1)
    (cube : ∀ᶠ i in U.f, ∀ f ∈ A,
      IsCompact ((S.chartAt (r.x f).style).cube ((r.x f).side ((lens i).micro f))))
    {P} (dep : l.Ambit U.f P)
    (gentle : r.Gentle (U.bind V) A c)
    {w} (climate : r.Climate (U.bind V) A c (r.AllowsMark A) w)
    (inv : ∀ᶠ u in (U.bind V).f, ∀ b j, c.cut u (b.remark j) = c.cut u b)
    {k : A.slots} (solo : ∀ j : A.slots, j = k) {z₀ : S.Timbre p}
    (tag : ∀ᶠ i in U.f, ∀ t : ℝ, ∀ᶠ j in (V i).f, TagSynch t z₀ ((r.v ⟨i,j⟩).tag k))
    (q : ∀ u, Sb (gen C (c.bundle u))) {a : ℕ} {α : ℝ}
    (whirl : n.Whirls h z₀ w k a (1/16))
    (ha : α ∈ Set.Ioc 0 (1/4))
    (bad : ∀ᶠ u in (U.bind V).f, ∃ b, r.Allows A a u b ∧
        2 * α * c.mass u < gap (c.cut u b) (q u)) :
    ∃ K L, IsCompact K ∧ IsCompact L ∧ ∃ s : I → S.Stem,
      (∀ᶠ i in U.f, (s i).d ∈ K ∧ P L i (s i).d ∧
        ∀ f ∈ A, (s i).offset f ∈ (S.chartAt (r.x f).style).cube ((r.x f).side ((lens i).micro f))) ∧
      ∀ᶠ u in (U.bind V).f,
        α / 8 * c.mass u ≤ gap (c.cut u (n.cm h (r.v u) A.slots (s u.1))) (q u) := by
  classical
  obtain ⟨pole,p0,N,m,esc⟩ := whirl
  obtain ⟨K,hK,g⟩ := l.glove m
  obtain ⟨d,tier⟩ := n.cm_tier h hK
  obtain ⟨κ,W,hw,ca⟩ := gentle (max m d) (α / 8) (by have := ha.1; positivity)
  obtain ⟨L,hL,dense⟩ := dep _ (S.levels.isCompact m)
  have gale := climate N (1/16) (by norm_num) 1 α ha
  refine ⟨K,L,hK,hL,?_⟩
  simp only [U.eventually_bind,← eventually_and]
  apply (U.eventually_exists (P := fun i (s : S.Stem) =>
    (s.d ∈ K ∧ P L i s.d ∧
      ∀ f ∈ A, s.offset f ∈ (S.chartAt (r.x f).style).cube ((r.x f).side ((lens i).micro f))) ∧
    ∀ᶠ j in (V i).f, α / 8 * c.mass ⟨i,j⟩ ≤
      gap (c.cut ⟨i,j⟩ (n.cm h (r.v ⟨i,j⟩) A.slots s)) (q ⟨i,j⟩))).mp
  filter_upwards [dense, tag, cube, U.eventually_bind.mp (bad.and (ca.and (gale.and inv)))]
    with i dense tag cube year
  obtain ⟨minH,t,D,hD,list,fl,recover⟩ := esc (κ (lens i))
  let box f := (S.chartAt (r.x f).style).cube ((r.x f).side ((lens i).micro f))
  have trial : ∀ᶠ j in (V i).f, ∃ e : S.Stem,
      e.d ∈ S.levels m ∧ e.aux ∈ list ∧ (∀ f ∈ A, e.offset f ∈ box f) ∧
      ∀ s : S.Stem, s.d ∈ K → e.aux = s.aux → (∀ f ∈ A, s.offset f ∈ box f) →
      ∀ w : l.Window, s.d = l.view e.d w → w.2.1 ∈ D →
        (∀ f ∈ A, (e.offset f)⁻¹ * w.1 * s.offset f ∈ W (lens i)) →
        α / 8 * c.mass ⟨i,j⟩ ≤ gap (c.cut ⟨i,j⟩ (n.cm h (r.v ⟨i,j⟩) A.slots s)) (q ⟨i,j⟩) := by
    filter_upwards [tag t,year] with j tag y
    obtain ⟨⟨b,pay,gap⟩,close,gale,inv⟩ := y
    obtain ⟨H,hH,low⟩ := Capsule.breach ha.1 gap (max (max 1 pole) minH)
    obtain ⟨hp,hm⟩ := max_le_iff.mp hH
    obtain ⟨one,dom⟩ := max_le_iff.mp hp
    have pos : 0 < H := p0.trans_le dom
    obtain ⟨forecast⟩ := gale H pos pole ⟨p0.le, by simpa⟩ H le_rfl (genRed H (q ⟨i,j⟩))
    obtain ⟨e,he,B,hB,found⟩ := recover _ tag _ _ H hm forecast b
      (barometer_climate a α ha.1 inv _ pos pay N)
    refine ⟨⟨e,B,b.offset⟩,he,hB,fun f hf => ?_,?_⟩
    · simpa only [micro,eq] using pay.inside f hf
    intro s sk sb inside w label hd off
    change B = _ at sb
    subst B
    obtain ⟨b',ti,bo,bl,high,sync⟩ := found _ hd
    have low' : c.barometer ⟨i,j⟩ H α (q ⟨i,j⟩) b' ≤ 3 * H / 4 :=
      high.trans ((add_le_add (by exact low) le_rfl).trans (by linarith only))
    apply Capsule.breach_follows ha.1 pos low'
    apply close H one _ _ _ _ w
    · intro k'
      rw [solo k',bl]
      exact label
    · intro k' s'
      rw [solo k',eq]
      exact sync s'
    · intro f hf
      rw [bo,eq]
      exact off f hf
    · exact ⟨ti.mono (le_max_left ..),fun f hf => by rw [bo]; exact pay.inside f hf⟩
    · exact ⟨(tier _ _ _ sk).mono (le_max_right ..),fun f hf => by rw [micro,eq]; exact inside f hf⟩
  obtain ⟨e,he⟩ := (V i).eventually_exists.mp trial
  obtain ⟨s,sk,sp,si,next⟩ := g.pick dense
    (he.mono fun _ x => x.1) fl (he.mono fun _ x => x.2.1) cube
    (he.mono fun _ x => x.2.2.1) hD (hw (lens i))
  refine ⟨s,⟨sk,sp,si⟩,?_⟩
  filter_upwards [he,next] with j ex hit
  obtain ⟨equal,w,hw⟩ := hit
  exact ex.2.2.2 _ sk equal si w hw.1 hw.2.1 hw.2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Station
