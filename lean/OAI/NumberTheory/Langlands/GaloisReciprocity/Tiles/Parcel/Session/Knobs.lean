module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Scene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.VolumeGain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FarAPI

/-!
# Dialling the packing radices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene]
open Scene

section
variable [Tick]

/-- Rough base. -/
def e := ⌈grep base⌉₊ + 1
def gain := e^2
def count := gain^2
def steps := count^2
/-- Cooling radix. -/
def J := fives (2*cash)
/-- Positive-sensor radix. -/
def N := J^count
/-- Temperature. -/
def amp := temp J

instance : NeZero e := by unfold e; infer_instance
instance : NeZero gain := by unfold gain; infer_instance
instance : NeZero count := by unfold count; infer_instance
instance : NeZero steps := by unfold steps; infer_instance
instance : NeZero J := by unfold J; infer_instance
instance : NeZero N := by unfold N; infer_instance

lemma gain_temp : gain * temp N = amp :=
  temp_power J gain (NeZero.pos _)

end

section
omit [Scene]
lemma rough : Huge base ∧ base ≤ glim ↑e ∧ (glim ↑e : HR) ≤ 2*base := by
  refine ⟨large,?_,?_⟩ <;> unfold e <;> pace [large]

lemma c_mod : Moderate base (glim ↑count) := by
  unfold count gain
  pace [rough]
lemma g_mod : Moderate base (glim ↑gain) := by
  unfold gain
  pace [rough]
lemma steps_mod : Moderate base (glim ↑steps) := by
  unfold steps
  pace [c_mod]
lemma c_big : Huge (glim ↑count : HR) := by
  unfold count gain
  pace [rough]

end

lemma logJ : Often (2*cash ≤ log J ∧ log J ≤ 3*cash) := by
  have h : Often (0 ≤ 2*cash ∧ 2*cash + log 5 ≤ 3*cash) :=
    Often.and (by pace [rich_cash]) (by pace [rich_cash])
  exact h.imp fun ⟨h,g⟩ => ⟨(fives_bits h).1,(fives_bits h).2.trans g⟩
lemma logN : Often (log N = count * log J) := .pure (by simp [N,log_pow])
lemma logNt : glim (log N) ≺ₙ glim (T^2) := by
  pace [logJ,logN,c_mod,kt,bt]
lemma amp_pos : Often (0 < amp) := by
  unfold amp temp
  pace [rich_cash, logJ]
lemma amp_scale : Limited (glim (amp^2 * cash)) := by
  unfold amp temp
  pace [logJ,rich_cash]
lemma amp_small : Infinitesimal (glim amp) := by
  unfold amp temp
  pace [logJ,rich_cash]
lemma temp_ac : Often (temp N ^ 2 * log N = 1) := by
  have h : Often (0 < log N) := by pace [logJ, rich_cash, logN, c_big]
  exact h.imp fun hn => by rw [temp,inv_pow,sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']

lemma chill : Infinitesimal (glim (K * √(F / log J))) := by
  pace [hk,hT,logJ]
lemma sensor_err : Negligible base (glim (K / √F)) := by pace [bt]
lemma exp_ample : PowerGap base (glim (exp F)) := by pace [bt]
lemma box_level : Limited (glim (amp^2 * box.m)) := by
  pace [amp_scale, hbox]

lemma distant : Distant L px T S prec cost amp box := by
  have h : Often (cash ≤ box.m) := trial.imp fun g => g.scale
  refine ⟨world,hT,hS,s_bot,?_,?_,box_level,?_,?_,?_,?_,?_⟩
  · pace [h,rich_cash]
  · exact Often.and (trial.imp fun g => g.valid) <| Often.and (by pace [kt,hbox]) <|
      Often.and (by pace [hT]) (amp_pos.imp fun h => h.le)
  · pace [amp_small,hT]
  · pace [amp_scale,s_top]
  · pace [amp_small,err]
  · pace [amp_scale,hcost]
  · exact trial.imp fun g p hp => g.far p hp _

lemma deep_range (n : ∀ [Tick], ℕ)
    (h : Often (prec ≤ log n ∧ log n ≤ prec+1)) :
    Often (DeepRange K F n J 1 ∧ DeepRange K F n N 1) := by
  have hn : Often (K*F ≤ log n ∧ log n ≤ exp F) :=
    Often.and (by pace [h,hT]) (by pace [h,hT])
  have hj : Often (K*F ≤ log J ∧ (1:ℕ)*log J ≤ exp F) :=
    Often.and (by pace [hk,hT,logJ]) (by pace [kt,logJ])
  have hp : Often (K*F ≤ log N ∧ (1:ℕ)*log N ≤ exp F) :=
    Often.and (by pace [hk,hT,logJ,logN,c_big]) (by pace [logNt,hT])
  exact (hn.and (hj.and hp)).imp fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ =>
    ⟨⟨a,b,⟨_,rfl⟩,c,by decide,d⟩,
      ⟨a,b,by unfold N J fives; rw [← pow_mul]; exact ⟨_,rfl⟩,e,by decide,f⟩⟩

/-- Pixel grid resolution and sensor. -/
class Receiver where
  n [Tick] : ℕ
  [ne [Tick] : NeZero n]
  depth : Often (prec ≤ log n ∧ log n ≤ prec+1)
  hold {V A : ∀ [Tick], Alphabet} {u : ∀ [Tick], V → ℝ} {a b : ℝ} :
    Stake M amp box u a b →
    ∀ p : ∀ [Tick], Port (V.prod (torus M.r n)) A, Deposit L T amp p u a b
  D [Tick] : L.Sensor N
  sensor : Often (D.Good K F n)

attribute [instance] Receiver.ne

lemma receiver [FarAPI] : Nonempty Receiver := by
  obtain ⟨n',_,r,far⟩ := FarAPI.mesh distant mesh (by pace [hT])
  let [Tick] := sensor_nonempty L N
  have h : Often (∃ d : L.Sensor N, d.Good K F n') :=
    (kit.and (deep_range n' r)).imp fun g => g.1.read _ _ g.2.2
  obtain ⟨d,gd⟩ := h.choose
  exact ⟨⟨n', r, far, d, gd⟩⟩

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
