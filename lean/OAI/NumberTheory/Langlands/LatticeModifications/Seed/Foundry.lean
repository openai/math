module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.TradeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-! # Kiln assembly -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

open scoped Classical

lemma density (Q : Gears) (x : Chip) :
    ∀ᶠ m in Micro.growing, Q.density x m ≤ exp (m.lg ^ (8.1:ℝ)) := by
  refine Micro.via_big fun _ hm => ?_
  rcases Nat.eq_zero_or_pos Q.g with h | h
  · simp only [Gears.density,h,pow_zero,mul_one]
    growth [hm.scale]
  · exact (hm.density Q x h).mono fun _ => And.right

variable {x : Chip} {g δ : ℝ}
variable {v : S.clock.Osc → ℝ} {a b c : ℝ} {τ : Type}
    {P : τ → SeedPatch q s} {loss : τ → ℝ}

/-- Numerical setting. Holds proofs to keep external fields definally. -/
structure Form (x : Chip) (m : Micro) (t : S.clock.Color) (v : S.clock.Osc → ℝ)
    (a b c : ℝ) (P : τ → SeedPatch q s) (loss : τ → ℝ) (u δ : ℝ) where
  o : Organ x m
  ht : ∀ i, m.Wrap (clock S.clock t i)
  hv : ∀ i, m.Wrap (v i)
  card : (Fintype.card S.clock.Osc : ℝ) ≤ m.shoe
  ha : m.Wrap a
  hb : m.Wrap (b-a)
  high : b ≤ c
  bound : m.Wrap c
  low i : loss i ≤ a
  yard i : Yard S (P i).mask m δ
  hu : 0 < u

variable (A : Form x m t v a b c P loss u δ)

abbrev Form.lathe : Lathe S.clock x m :=
  ⟨_,A.ht,_,A.hv,A.o,A.card,_,_,_,A.ha,A.hb,A.high,A.bound⟩

abbrev Form.roller : Roller A.lathe P u δ :=
  ⟨_,A.low,A.yard,A.hu⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}

variable {ε : ℝ}

lemma common_foundry [Plaque.Tiling] (ok : S.OkLie) (hh : l.HeightLaws)
    (axis : ∀ q : l.Quake, q.Axis) (trade : f.TradeLaw)
    (sh : f.Shutters) (x : Chip)
    (hv : ∀ i, 0 < v i) (hg : 0 < g) (ha : 0 < a) (hb : a < b) (hc : b ≤ c)
    (hd : 0 < δ) (half : δ ≤ 1/2) (le : δ ≤ ε/6) :
    ∃ cost > 0, ∀ (n : ℕ) (B : ℝ) {τ : Type} [Fintype τ]
      (mask : τ → Jordan (Offset.Haar S.n F S.b)),
    ∀ᶠ m in Micro.growing,
      ∀ {q : l.Quake} {s : Bool} {u}, Chamber q s v u g →
      ∀ {t}, ‖t‖ ≤ B → (∀ i, m.Wrap (clock S.clock t i)) →
      ∀ {score}, |score| ≤ B →
      ∀ (P : τ → SeedPatch q s), (∀ i, (P i).mask = mask i) →
      (∀ i, (P i).Snug n n Set.univ) →
      ∀ (loss : τ → ℝ), (∀ i, loss i ≤ a) →
      ∃ A : Form x m t v a b c P loss u δ,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → Pass q s v m u g n t D x → Nonempty (Kiln f A.roller g n ε cost score D) := by
  obtain ⟨μ,hμ,r,⟨hr,lt⟩,k,hk,flash⟩ := sh.osc S ok (dial x) S.clock.Osc hd
  have pos : 0 < k * (μ^2)⁻¹ ^ S.clock.totalDim := by positivity
  refine ⟨_,pos,?_⟩
  intro n B τ _ mask
  obtain ⟨b',bp,det⟩ := hh.song_bound B n
  have yards := eventually_all.mpr fun i => yard ok (mask i) hd (by linarith)
  have vwrap := eventually_all.mpr fun i => Micro.wrap (hv i)
  let Q := f.gears S.chassis
  filter_upwards [trim ok,yards,vwrap,density Q x,
    trade S.chassis,flash (bp.trans_le (le_max_left b' B)),
    Micro.le_shoe (max b' B),Micro.le_shoe (Fintype.card S.clock.Osc),
    Micro.le_shoe (∑ i, (Offset.Haar S.n F S.b).real (mask i)),
    Micro.le_shoe (budget v a (k * (μ^2)⁻¹ ^ S.clock.totalDim)),
    Micro.giant,Micro.wrap ha,Micro.wrap (sub_pos.mpr hb),
    Micro.wrap (ha.trans (hb.trans_le hc)),Micro.wrap hg,Micro.wrap hd,
    Micro.wrap hμ,Micro.wrap hr,Micro.wrap (sub_pos.mpr lt),Micro.wrap pos]
    with m trim yard vw density trade flash safe card area budget hm aw bw cw gw dw
      μw rw' margin pw q s u ch t ht htick score hs P eq snug loss low
  let A : Form x m t v a b c P loss u δ :=
    ⟨⟨μ,r,hm,μw,rw',margin⟩,htick,vw,card,aw,bw,hc,cw,low,
      fun i => (show Nonempty (Yard S (P i).mask m δ) by rw [eq]; exact yard i).some,ch.1⟩
  obtain ⟨list,flash⟩ := flash (m.seedTile_side _)
  refine ⟨A, ?_⟩
  intro C _ _ _ _ _ _ _ D hD pass
  refine ⟨⟨⟨dw,half,le⟩,⟨trim,ok,axis _,gw,ch,snug⟩,
    ⟨pass,trade hD,k,list,rfl,_,hs.trans (le_max_right b' B),safe,
      fun y hy => (det y hy ht s m _ _).mono (le_max_left ..),flash hD⟩,
    ⟨rfl,pw,budget,by simpa only [SeedPatch.area,eq] using area,
      A.lathe.density_le Q density,zero_lt_one,one_le_exp (by positivity)⟩⟩⟩

lemma foundry [Plaque.Tiling] (ok : S.OkLie) (hh : l.HeightLaws)
    (axis : ∀ q : l.Quake, q.Axis) (trade : f.TradeLaw)
    (sh : f.Shutters) (x : Chip)
    (hv : ∀ i, 0 < v i) (hg : 0 < g) (ha : 0 < a) (hb : a < b) (hc : b ≤ c)
    (hd : 0 < δ) (half : δ ≤ 1/2) (le : δ ≤ ε/6) :
    ∃ cost > 0, ∀ (n : ℕ) (B : ℝ) {τ : Type} [Fintype τ]
      (mask : τ → Jordan (Offset.Haar S.n F S.b)),
    ∀ᶠ m in Micro.growing,
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
      f.has D →
      ∀ {q : l.Quake} {s : Bool} {u}, Chamber q s v u g →
      ∀ {t}, ‖t‖ ≤ B → Pass q s v m u g n t D x →
      ∀ {score}, |score| ≤ B →
      ∀ (P : τ → SeedPatch q s), (∀ i, (P i).mask = mask i) →
      (∀ i, (P i).Snug n n Set.univ) →
      ∀ (loss : τ → ℝ), (∀ i, loss i ≤ a) →
      ∃ A : Form x m t v a b c P loss u δ,
        Nonempty (Kiln f A.roller g n ε cost score D) := by
  obtain ⟨cost,pos,h⟩ := common_foundry ok hh axis trade sh x hv hg ha hb hc hd half le
  refine ⟨cost,pos,?_⟩
  intro n B τ _ mask
  filter_upwards [h n B mask] with m h C _ _ _ _ _ _ _ D hD q s u ch t ht pass
    score hs P eq snug loss low
  obtain ⟨A,h⟩ := h ch ht pass.clock_wrap hs P eq snug loss low
  exact ⟨A,h hD pass⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
