module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Park
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.OpenShop
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Uniform PG parameter selection

Single forecast at each scope handles all possible depots. On a compact
pigment range get a common depot from Park. On speeds bounded below, get
a common lower slope. Thus a bid works everywhere on this shape and scope,
uniform even in the quake tags and path choices. Finally take a worst case
over *all* scope/shape pairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall

/-- Reservoir accepts approved crowns with a trace giving our label amounts. -/
def Accepted (c : Census) (r : Reservoir) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {g : Rise l Unit} {D : Diadem g} (k : Crown D),
    c.accept k → ∃ ν, r.accept ν k.epoch ∧ Setting.Trace.Amounts ν (Hill.weight l)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

private theorem valid (g : Rise l Unit) (ho : g.Ordinary)
    {u} (h : S.clock.Bold p (g.y ()).order u) :
    (g.shape g.base).ValidWidth (shapeWidth g u) := by
  rintro ⟨⟩
  let A := (g.y ()).arr false
  have e : (fun j => shapeWidth g u ⟨(),j⟩) =
      S.clock.span (S.clock.bleed u) ∘ A.panelEquiv :=
    funext fun j => g.sumPair_split (g.one u) ((), A.panelEquiv j)
  rw [e]
  clear e
  induction h with
  | @ink d _ ht hs =>
    have e : (g.y ()).order d = (g.y ()).order false := by
      cases d; exact rfl; exact (ho ()).symm
    rw [e] at ht
    rw [ClockData.bleed_ink]
    exact A.inBand_wallWidth p.prop.pos ht hs
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add]
    exact InBand.add h₁ h₂
  | smul _ ht h =>
    rw [map_smul, map_smul]
    exact InBand.smul h ht

private theorem speed {s : Spire l} (a : Airspace s)
    (hs : s.Sane) (hr : s.Rational) (σ : ℝ)
    (hw : ∀ j, σ ≤ s.w j) :
    a.hill.w.Native ∧
      (∀ i j, ∃ q : ℚ, a.hill.w i j = q) ∧
      (∀ i j, min 1 σ ≤ a.hill.w i j) := by
  let A := s.q.arr false
  refine ⟨fun _ => (A.boxSpeed_fast p.prop.pos hs.native).1, ?_⟩
  let P x := (∃ q : ℚ, x = (q : ℝ)) ∧ min 1 σ ≤ x
  have wn (j) : P (s.w j) := ⟨(hr j).imp fun _ => Eq.symm, (min_le_right ..).trans (hw j)⟩
  have h (j) : P (A.boxSpeed p s.w j) := by
    unfold Arrangement.boxSpeed
    rcases j with i | i
    · cases i using Fin.cases with
      | succ i => exact wn _
      | zero =>
        rcases A.profile.boxWeight_frame p (s.w ∘ A.panelEquiv) with ⟨-, e⟩ | ⟨k,-,e⟩
        · rw [e]
          exact ⟨⟨1,by simp⟩, min_le_left ..⟩
        · rw [e]
          let j := A.panelEquiv (.inl k)
          change P ((p.val:ℝ) * s.w j)
          obtain ⟨⟨q,hq⟩,hq'⟩ := wn j
          exact ⟨⟨p.val * q, by rw [hq]; push_cast; rfl⟩, hq'.trans (le_mul_of_one_le_left
            (hs.native.pos j).le (by exact_mod_cast p.prop.one_lt.le))⟩
    · exact wn _
  exact ⟨fun _ j => (h j).1, fun _ j => (h j).2⟩

variable [Advance] {c : Census} {r : Reservoir}

private theorem local_bid (ha : Accepted c r) (hb : r.Blooming)
    (g : Rise l Unit) (ho : g.Ordinary)
    (K : Set (S.clock.Pigment → ℝ)) (hc : IsCompact K)
    (hv : ∀ u ∈ K, S.clock.Bold p (g.y ()).order u)
    (σ : ℝ) (hp : 0 < σ) :
    ∃ b : Bid, b.Good ∧
      (0 < S.clock.totalDim →
      ∀ (s : Spire l), s.Sane → s.Rational → (∀ j, σ ≤ s.w j) →
        ∀ n : Unbiased s, Low s n = g →
        ∀ (D : Diadem (Low s n)), D.Fits (fun _ => s.q.tag) →
        ∀ k : Crown D, c.accept k →
        ∀ (a : Airspace s), ∀ u ∈ K, Promising a k.province u b) := by
  obtain ⟨γ,f,hf⟩ := Advance.forecast l
  obtain ⟨m,hm⟩ := hb (g.shape g.base)
  obtain ⟨d,hd,hSh⟩ := hm (hc.image (shapeWidth g).continuous_of_finiteDimensional)
    (by rintro _ ⟨u,hu,rfl⟩; exact valid g ho (hv u hu))
  let ρ := min 1 σ
  have hρ : 0 < ρ := lt_min one_pos hp
  have hκ := mul_pos hρ hd.slope
  let cost := d.C * ∑ i, f (d.depot i).stab
  let b : Bid := ⟨2 / (ρ*d.κ), max cost 1, γ⟩
  have hg : b.Good :=
    ⟨div_pos (by norm_num) hκ, zero_lt_one.trans_le (le_max_right ..), hf.gamma⟩
  refine ⟨b,hg, ?_⟩
  rintro hdim s hs hr hw n rfl D ht k hk a u hu
  let v := d.ave (l.setting Unit) a.hill.w
  obtain ⟨ν, acc, am⟩ := ha k hk
  have tuned := (D.stamp.active (Low s n) (Low s n).base D.floor _ ht).tuned
  obtain ⟨p,sells,park⟩ := hSh tuned acc am
  obtain ⟨wn,wr,ws⟩ := speed a hs hr σ hw
  obtain ⟨x,_,_,pr⟩ := park (Set.mem_image_of_mem _ hu) wn wr hρ ws
  have act := active k ht a ho u (hv u hu) sells
  have hl : a.hill.Laurel (plaza a k.province u) v x (ρ*d.κ) d.C := by
    refine ⟨rfl, (a.hill_dim.symm ▸ hdim), pr _ act,rfl,rfl,rfl,one_pos,?_⟩
    rw [act.gross]
    apply mul_nonneg zero_le_one
    apply le_of_lt
    apply Shape.volume_pos
    rintro ⟨i,j⟩
    exact (valid (Low s n) ho (hv u hu) i).pos j
  refine ⟨v, b, hg, ⟨le_rfl, fun _ _ => le_rfl⟩, fun r hr => hf.sunny _ hl hr ?_ ?_⟩
  · exact le_max_left cost 1
  · exact (mul_div_cancel₀ 2 hκ.ne').ge

theorem coverage (ha : Accepted c r) (hb : r.Blooming)
    (S : FieldSetup F) : (broadcast S c).Coverage := by
  intro p K σ hp hc hv
  have := finite_scope (S := S) p
  have := finite_shape (S := S)
  have (l : S.Scope p) : Finite (Rise l Unit) := Finite.of_injective Rise.y (fun _ _ => Rise.ext)
  let I := (l : S.Scope p) × {g : Rise l Unit // g.Ordinary}
  choose bid hG ok using fun i : I =>
    local_bid ha hb i.2.val i.2.property _ (hc _) (hv _) σ hp
  obtain ⟨b,hg,hb⟩ := Bid.aggregate hG
  refine ⟨b,hg, ?_⟩
  rintro q u hu w hw hdim _ l s rfl rfl hs hs' n D ht k hk a
  let i : I := ⟨l, Low s n, fun _ => hs'.ordinary⟩
  exact (ok i hdim s hs' hs hw n rfl D ht k hk a u hu).weaken (hb i)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
