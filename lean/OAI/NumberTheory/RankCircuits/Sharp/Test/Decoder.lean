module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Channel
public import OAI.NumberTheory.RankCircuits.Sharp.Layers
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Prefix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField Encoder

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {α : Type} [Finite α] (u : Radio K S two α)

/-- Test at the prime 2, equipped with local layer laws. -/
structure Decoder (ϖ : 𝓞 K) (r : ℕ) extends Layers ϖ r u.w where
  pos : 0 < r

namespace Decoder

variable {u} {ϖ : 𝓞 K} {r : ℕ} (d : u.Decoder ϖ r)

/-! ## Noise -/

def noise : u.Channel where
  I := ⨅ n, d.layer n
  stable F U h x hx := by
    rw [Ideal.mem_iInf] at hx ⊢
    exact fun n => d.stable n F U h x (hx n)
  sat n h x hx := by
    rw [Ideal.mem_iInf] at hx ⊢
    rw [nsmul_eq_mul] at hx
    exact d.saturated x n h hx

lemma noise_mem (x : u.B) : x ∈ d.noise.I ↔ ∀ n, x ∈ d.layer n :=
  Ideal.mem_iInf

def hue : u.R.Hue := ⟨d.noise.port,d.noise.all,d.noise.ideal⟩

lemma ink_iff (x : α → 𝓞 K) :
    d.hue.ink.On (u.hear x) ↔ u.w.Quiet x := by
  refine (d.noise.on_iff x).trans (Iff.trans ?_ (d.silence x))
  simp only [d.noise_mem]
  exact ⟨fun h n F U c p => h F U c p n, fun h F U c p n => h n F U c p⟩

lemma like_iff (x y : α → 𝓞 K) :
    d.hue.Like (u.hear x) (u.hear y) ↔ u.w.Quiet (x - y) := by
  rw [Stage.Hue.Like, ← map_sub,d.ink_iff]

/-! ## Layer ultrapowers -/

def image (n : ℕ) : AddSubgroup u.Q :=
  (d.layer n).toAddSubgroup.map u.inc.toAddMonoidHom

lemma image_mem (n : ℕ) (x : u.B) :
    u.inc x ∈ d.image n ↔ x ∈ d.layer n := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  cases u.inc_inj e
  exact hy

open Microscope Filter

lemma regular (n : ℕ) : Stable u.spectrum (d.image n) := by
  intro F U h
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_, d.stable n F U h x hx, (u.spectrum_inc F U x).symm⟩

def port (n : ℕ) : u.R.Port := (d.regular n).port u.T

lemma at_embed (n : ℕ) (x) : d.port n (u.embed x) ↔ x ∈ d.layer n :=
  ((d.regular n).embed_iff _).trans (d.image_mem n x)

lemma anti_port : Antitone d.port :=
  fun _ _ h => Stable.mono _ (d.regular _) (d.regular _) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,d.anti h hx,rfl⟩)

lemma product (m n : ℕ) :
    (d.port m).Product (d.port n) (d.port (m+n)) :=
  Stable.product _ (d.regular _) (d.regular _) (d.regular _) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,d.mul m n (Ideal.mul_mem_mul hx hy),map_mul u.inc x y⟩)

lemma double (n : ℕ) (x : u.R.A) (hx : d.port n x) :
    d.port (n+r) (x*2) := by
  refine d.product n r hx ?_
  rw [← map_ofNat u.embed 2,d.at_embed]
  exact d.two_mem

abbrev series (x : Index → u.Q) : u.R.A := seq _ _ x

@[elab_as_elim]
lemma series_ind {P : u.R.A → Prop} (x) (h : ∀ x, P (series x)) : P x :=
  Microscope.seq_ind _ _ x h

lemma test (n : ℕ) (x : Index → u.Q) :
    d.port n (series x) ↔ ∀ᶠ i in flt, x i ∈ d.image n := Iff.rfl

lemma strict_port (n : ℕ) (x : u.R.A) (hx : d.port n x) (h : d.port (2*n+1) (x^2)) :
    d.port (n+1) x := by
  induction x using series_ind with | _ x =>
  rw [show (series x)^2 = series (fun i => x i ^ 2) from seq_sq ..] at h
  rw [d.test] at hx h ⊢
  filter_upwards [hx,h] with i g k
  obtain ⟨y,hy,e⟩ := g
  change u.inc y = _ at e
  rw [← e, ← map_pow,d.image_mem] at k
  exact ⟨y,d.strict n y hy k, e⟩

lemma step_port (n : ℕ) (x : u.R.A) (hx : d.port 0 x) :
    d.port (n+1) ((ϖ:K) • x) ↔ d.port n x := by
  induction x using series_ind with | _ x =>
  change d.port _ (series (fun i => (ϖ:K) • x i)) ↔ _
  rw [d.test] at hx
  rw [d.test,d.test]
  refine eventually_congr (hx.mono ?_)
  rintro i ⟨y,-,e⟩
  change u.inc y = _ at e
  rw [← e, Algebra.smul_def (ϖ:K) (u.inc y), ← u.inc_ofR, ← map_mul, d.image_mem,d.image_mem,d.step]

lemma quiet_port {x} (hx : d.port 0 x) (h : d.hue.ink x) (n) : d.port n x := by
  induction x using series_ind with | _ x =>
  change ∀ᶠ i in flt, x i ∈ u.rational d.noise.I at h
  rw [d.test] at hx ⊢
  filter_upwards [hx,h] with i g k
  obtain ⟨y,-,e⟩ := g
  change u.inc y = _ at e
  rw [← e,u.rational_inc d.noise.sat,d.noise_mem] at k
  exact ⟨y,k n,e⟩

def layers : u.R.Layers where
  port := d.port
  all n := (d.regular n).port_all _
  anti := d.anti_port
  product := d.product
  twice n x hx := by
    rw [← mul_two]
    exact d.anti_port (Nat.add_le_add_left d.pos n) (d.double n x hx)
  strict := d.strict_port

lemma decoding : d.layers.Decode d.hue ϖ :=
  ⟨d.quiet_port,d.step_port⟩

lemma level_zero (x : α → 𝓞 K) : d.layers.Level 0 (u.hear x) := by
  rw [hear_eq]
  exact ((d.at_embed ..).mpr (by rw [d.top]; exact Submodule.mem_top)).on

lemma level_iff (n : ℕ) (x : α → 𝓞 K) :
    d.layers.Level n (u.hear x) ↔
      ∀ F U, IsCell U → PosBand U → u.recd F U x ∈ d.layer n := by
  have st : (d.port n).Stable := (d.regular n).port_stable _
  change (d.port n).On _ ↔ _
  rw [st.on_iff]
  refine forall_congr' fun F => forall_congr' fun U => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_

  rw [u.e_hear F U x]
  exact d.at_embed n _

lemma quiet_of_level (x : α → 𝓞 K) (h : ∀ n, d.layers.Level n (u.hear x)) :
    u.w.Quiet x :=
  (d.silence x).mp fun n => (d.level_iff n x).mp (h n)

lemma quiet_of_digit (k : ℕ) (x : α → 𝓞 K)
    (h : d.layers.Level (k*r) (u.hear x))
    (sep : ∀ a b, (2:𝓞 K)^k ∣ x a - x b → x a = x b) :
    u.w.Quiet x :=
  d.decode k x ((d.level_iff _ _).mp h) sep

lemma level_two_pow (k : ℕ) (x : α → 𝓞 K) :
    d.layers.Level (k*r) ((2:K)^k • u.hear x) := by
  induction k with
  | zero => simpa using d.level_zero x
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ',mul_smul]
    intro p
    rw [map_smul,two_smul, ← mul_two]
    exact d.double _ _ (ih p)

end Decoder
end Radio

end OAI.NumberTheory.RankCircuits.Sharp
