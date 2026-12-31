module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Reels

/-! Cross test along the source band. Auxiliary bright mode is the one reading the Frobenius direction. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {X : Input p} {K : ℝ} {d : ℕ}

def Input.live (X : Input p) : X.Axis := if h : 0 < X.key.n then Fin.succ ⟨0,h⟩ else 0

lemma Input.mode_live {m : ℕ} (x : X.V m) : X.mode X.live x = x := by
  unfold live
  split
  · exact X.mode_succ ..
  · rename_i h; funext i; exact False.elim (h (Nat.zero_le _ |>.trans_lt i.isLt))

section
variable {r : Badge X}

abbrev ray (r : Badge X) (c : Cartridge X r.m) (s : Side) (b : Band) (u : X.Axis) :=
  (r.mast c s).stroke b u

lemma ray_high (c : Cartridge X r.m) (b u) : (ray r c .high b u).level = 3 := r.high

lemma ray_signal (c : Cartridge X r.m) (b f u v i j) :
    pairing ((ray r c .low b u).tag c.C i) ((ray r c .high f v).tag c.C j) =
    r.signal c.C (c.direction .low b u i) (c.direction .high f v j) := by
  rw [r.read_stroke, r.read_stroke]
  rfl

lemma ray_price [EN.PredictionResults] {c : Cartridge X r.m} (hc : c.Valid X.q K d)
    {b f : Band} (hb : b.Good) (hf : f.Good)
    {k} (hk : k ∈ X.good)
    {i j} (a : 0 < (shot .low k).area ((c.pix .low b).shape i) ((c.pix .high f).shape j))
    {g e : ℝ} (hg : (r.tile.errors 0).ncard ≤ exp g)
    (he : (r.tile.errors (PadicInt.toZModPow r.m (X.a k 1))).ncard ≤ exp e)
    (u v : X.Axis) :
    3 - 2*(|g|+|e|)/r.weight ≤
      pairing ((ray r c .low b u).tag c.C i) ((ray r c .high f v).tag c.C j) := by
  erw [ray_signal]
  apply r.brighten hc.climate
  simp only [Cartridge.direction,Input.mode]
  have h0 : (r.tile.errors 0).ncard ≤ exp (|g|+|e|) := hg.trans
    (exp_le_exp.mpr ((le_abs_self g).trans (le_add_of_nonneg_right (abs_nonneg _))))
  split
  · rw [zero_dotProduct]; exact h0
  · split
    · rw [dotProduct_zero]; exact h0
    · rw [hc.line_pair hb hf rfl hk a]
      exact he.trans (exp_le_exp.mpr ((le_abs_self e).trans
        (le_add_of_nonneg_left (abs_nonneg _))))

end
variable [Scope] [Clock] {r : ∀ [Tick], Badge X} {c : ∀ [Tick], Cartridge X r.m}

lemma Rackup.ray_edge [EN.PredictionResults]
    (h : Rackup K d r c)
    {k : ∀ [Tick], Nat.Primes} (hk : Often (k ∈ X.good))
    (hd : Dust r (PadicInt.toZModPow r.m (X.a k 1)))
    {b f : ∀ [Tick], Band} (hb : Often b.Good) (hf : Often f.Good)
    (u v : ∀ [Tick], X.Axis) :
    Edge c.C (ray r c .low b u) (ray r c .high f v)
      (.refl r.word) (.refl r.word) k 0 := by
  obtain ⟨g,ng,hg⟩ := h.zero
  obtain ⟨e,ne,he⟩ := hd
  have e0 : ink (2*(|g|+|e|)/r.weight) = 0 := by
    apply ink_eq_zero.mpr
    have eqn : glim (2*(|g|+|e|)/r.weight) =
        glim (2*(|g/r.weight|+|e/r.weight|)) := by
      pulse; rw [mul_div_assoc,add_div,abs_div,abs_div,abs_of_pos r.weight_pos]
    rw [eqn,glim_mul,glim_ofNat,glim_add,glim_abs,glim_abs]
    exact (limited_ofNat _).moderate.mul_negligible (ng.abs.add ne.abs)
  intro i j a
  rw [←e0,← ink_sub]
  apply ink_le
  pulse [h.ok,hk,hb,hf,hg,he,a] with hc k' b' f' g' e' a'
  rw [ray_high,Rack.run_refl,Rack.run_refl]
  exact ray_price hc b' f' k' a' g' e' u v

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
