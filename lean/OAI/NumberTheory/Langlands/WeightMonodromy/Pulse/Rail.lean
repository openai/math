module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Path
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bundle

/-!
# Packaged chain

`Rail` = chain parameters and packing. `clean` is the sum of home chain
outputs on the first n digits, lifted (only its reduction matters).
The outputs need not strictly commute with shortening, scaling, etc.,
but behave up to hot difference. This also applies after removing hot
layers of inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Chain Analysis.Langlands.Square NumberField

structure Rail (X : ℝ) extends Pack X where
  m : ℕ
  large : Large X
  pos : 1 ≤ m
  le : (m : ℝ) ≤ X

namespace Rail

variable {X : ℝ} (T : Rail X)

def A (j) := (T.get j).anchor T.m

def D (j) := (T.get j).drive

def C (j) := (T.get j).home

lemma reg (j) : Region (T.A j) :=
  ((T.good j).sector_anchor T.le).region

lemma sep : Separate T.D :=
  ⟨fun j => (T.good j).sector_drive.region, T.drive⟩

lemma sep_out : Separate T.C :=
  ⟨fun j => (T.good j).sector_home.region, T.home⟩

abbrev Row (K : GField) := Fin T.n → Ω → 𝓞 K

variable {K : GField}

structure Input (W : Web) (s : Set ℕ) (a b : T.Row K) : Prop where
  anchor : Packet W s T.A a
  drive : Packet W s T.D b

def line (W : Web) (n : ℕ) (a b : T.Row K) (j) :=
  (T.get j).chain T.m (digits W.p n (a j)) (digits W.p n (b j))

def clean (W : Web) (n : ℕ) (a b : T.Row K) (z : Ω) : 𝓞 K :=
  ((∑ j, T.line W n a b j T.m) z).rep

variable {T} {W : Web} {s t : Set ℕ} {a b c d : T.Row K}
  {n : ℕ} {i} {M : Model (W.B i)} {H : ℝ}

lemma dig_clean :
    digits W.p n (T.clean W n a b) = ∑ j, T.line W n a b j T.m :=
  funext fun _ => red_rep _

lemma warm_clean :
    Warm M H (T.clean W n a b) ↔ Warm M H (∑ j, T.line W n a b j T.m) :=
  ⟨fun h => dig_clean ▸ h.digits ..,fun h => h.map _⟩

lemma warm_dig_clean :
    Warm M H (digits W.p n (T.clean W n a b)) ↔ Warm M H (T.clean W n a b) :=
  dig_clean.symm ▸ warm_clean.symm

lemma line_zero (j) : T.line W n a b j 0 = digits W.p n (a j) := by
  rw [line, Template.chain]

namespace Input

lemma mono (hx : T.Input W s a b) (hst : s ⊆ t) :
    T.Input W t a b :=
  ⟨hx.anchor.mono hst, hx.drive.mono hst⟩

lemma uses_line (hx : T.Input W s a b) (n j k) :
    Uses s (T.line W n a b j k) :=
  (T.get j).uses_chain _ ((hx.anchor j).uses.map _) ((hx.drive j).uses.map _) k

variable [Calibrated W]

lemma add (hx : T.Input W s a b) (hy : T.Input W s c d) :
    T.Input W s (a+c) (b+d) :=
  ⟨hx.anchor.add hy.anchor T.reg, hx.drive.add hy.drive T.sep.region⟩

lemma path (hx : T.Input W s a b) (n j) {E : ℝ} (hE : 0 ≤ E) :
    Path M (T.get j) T.m E (digits W.p n (b j)) (T.line W n a b j) :=
  chain_path (T.good _) T.le hE
    ((hx.anchor j).uses.map _) ((hx.drive j).uses.map _)
    (((hx.anchor j).typed i M).map _) (((hx.drive j).typed i M).map _)

lemma packet (hx : T.Input W s a b) (n) :
    Packet W s T.C (fun j => T.line W n a b j T.m) := by
  intro j
  refine ⟨hx.uses_line .., fun i M => ?_⟩
  unfold C; rw [← (T.get j).strip_last T.m]
  exact (hx.path n j le_rfl).strip le_rfl

lemma uses (hx : T.Input W s a b) (n) :
    Uses s (T.clean W n a b) :=
  (hx.packet n).uses_sum.map _

lemma extract (hx : T.Input W s a b) (hH : 0 ≤ H)
    (h : Warm M H (T.clean W n a b)) (j) :
    Warm M H (T.line W n a b j T.m) :=
  T.sep_out.warm ((hx.packet n).typed i M) hH (warm_clean.mp h) j

lemma rise (hx : T.Input W s a b) {E} (hE : 0 ≤ E)
    (ha : ∀ j, Warm M (E / ratio X) (a j)) (n) :
    Warm M (trail X E T.m) (T.clean W n a b) := by
  apply warm_clean.mpr
  apply Warm.sum; intro j _
  exact (hx.path n j hE).rise (T.good _) T.le hE (by rw [line_zero]; exact (ha j).digits ..)
    le_rfl

/-- Compare any packed path with scaled clean output. -/
lemma compare (hx : T.Input W s a b) {E} (hE : 0 ≤ E)
    (r q : ℕ) {z : Ω → 𝓞 K} {d : T.Row K}
    {y : Fin T.n → ℕ → Ω → Word K W.p n}
    (hp : ∀ j, Path M (T.get j) T.m E (digits W.p n (d j)) (y j))
    (hz : digits W.p n z = ∑ j, y j T.m)
    (ha : ∀ j, Warm M (E / ratio X) (y j 0 - digits W.p n ((W.p : Ω → 𝓞 K)^r * a j)))
    (hb : ∀ j, Warm M E (digits W.p n (d j - (W.p : Ω → 𝓞 K)^q * b j))) :
    Warm M (trail X E T.m)
      (digits W.p n (z - (W.p : Ω → 𝓞 K)^(r+q*T.m) * T.clean W n a b)) := by
  rw [map_sub,map_mul,dig_clean,hz,map_pow,map_natCast,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Warm.sum
  intro j _
  rw [pow_add,pow_mul]
  have h := (hx.path (M := M) n j hE).scale ((W.p : Word K W.p n)^r) ((W.p : Word K W.p n)^q)
  refine (hp j).compare (T.good _) T.le hE h ?_ ?_ le_rfl
  · specialize ha j
    rw [map_mul,map_pow,map_natCast] at ha
    simpa only [pow_zero,mul_one,line_zero]
  · specialize hb j
    rwa [map_sub,map_mul,map_pow,map_natCast] at hb

lemma peel (hx : T.Input W s a b) (q n : ℕ)
    {d : T.Row K} {y : Fin T.n → ℕ → Ω → 𝓞 K}
    (hH : 0 ≤ H)
    (hp : ∀ j, Path M (T.get j) T.m (boost X T.m H) (d j) (y j))
    (ha : ∀ j, y j 0 = a j)
    (hb : ∀ j, Warm M (boost X T.m H) (d j - (W.p : Ω → 𝓞 K)^q * b j)) :
    Warm M H (digits W.p n ((∑ j, y j T.m) -
      (W.p : Ω → 𝓞 K)^(q*T.m) * T.clean W n a b)) := by
  rw [← trail_boost T.large T.m H,← zero_add (q*T.m)]
  exact hx.compare (boost_nonneg T.large hH _) 0 q (d:=d)
    (fun j => (hp j).map (red K W.p n)) (map_sum ..)
    (fun j => by erw [ha,pow_zero,one_mul, sub_self]; exact Warm.zero)
    (fun j => (hb j).digits ..)

/-- Descent to lower digits when inputs agree. -/
lemma descend (hx : T.Input W s a b) (hy : T.Input W t c d)
    {l} (hl : l ≤ n)
    (ha : ∀ j, digits W.p l (c j) = digits W.p l (a j))
    (hb : ∀ j, digits W.p l (d j) = digits W.p l (b j))
    (hH : 0 ≤ H) :
    Warm M H (digits W.p l (T.clean W n c d - T.clean W l a b)) := by
  let y j k := (shorten hl) ∘ T.line W n c d j k
  have hE := boost_nonneg T.large hH T.m
  have eq (z : Ω → 𝓞 K) : shorten hl ∘ digits W.p n z = digits W.p l z :=
    funext fun _ => shorten_red ..
  have hp j : Path M (T.get j) T.m (boost X T.m H) (digits W.p l (d j)) (y j) := by
    rw [← eq]
    exact (hy.path _ j hE).map _
  have hz : digits W.p l (T.clean W n c d) = ∑ j, y j T.m := by
    rw [← eq,dig_clean]
    ext; simp only [Function.comp_apply,y,Finset.sum_apply,map_sum]
  have ia j : Warm M (boost X T.m H / ratio X) (y j 0 - digits W.p l ((W.p : Ω → 𝓞 K)^0 * a j)) := by
    dsimp only [y]; rw [pow_zero,one_mul,line_zero,eq,ha,sub_self]; exact Warm.zero
  have ib j : Warm M (boost X T.m H) (digits W.p l (d j - (W.p : Ω → 𝓞 K)^0 * b j)) := by
    rw [map_sub,pow_zero,one_mul,hb,sub_self]; exact Warm.zero
  simpa only [zero_mul,zero_add,pow_zero,one_mul,trail_boost T.large]
    using hx.compare hE 0 0 hp hz ia ib

lemma peel_short (hx : T.Input W s a b) (q n : ℕ)
    {d : T.Row K} {y : Fin T.n → ℕ → Ω → 𝓞 K}
    (hH : 0 ≤ H)
    (hp : ∀ j, Path M (T.get j) T.m (boost X T.m H) (d j) (y j))
    (ha : ∀ j, y j 0 = a j)
    (hb : ∀ j, Warm M (boost X T.m H) (d j - (W.p : Ω → 𝓞 K)^q * b j)) :
    Warm M H (digits W.p (q*T.m + n) ((∑ j, y j T.m) -
      (W.p : Ω → 𝓞 K)^(q*T.m) * T.clean W n a b)) := by
  have hy := hx.descend (M:=M) hx (Nat.le_add_left n (q*T.m)) (fun _ => rfl) (fun _ => rfl) hH
  have hz := (Warm.shifted_iff (i:=q*T.m) rfl).mpr hy
  have h := (hx.peel q (q*T.m + n) hH hp ha hb).add hz
  rwa [← map_add,mul_sub,sub_add_sub_cancel] at h

lemma strip (hx : T.Input W s a b) (hy : T.Input W t c d)
    (ha : ∀ j, M.Hot (c j - (W.p : Ω → 𝓞 K) * a j))
    (hb : ∀ j, M.Hot (d j - (W.p : Ω → 𝓞 K) * b j))
    (hH : 0 ≤ H) (n) :
    Warm M H (digits W.p n (T.clean W n c d - (W.p : Ω → 𝓞 K)^(T.m+1) * T.clean W n a b)) := by
  have hE := boost_nonneg T.large hH T.m
  rw [add_comm,← one_mul T.m,← trail_boost T.large T.m H]
  apply hx.compare hE 1 1 (fun j => hy.path _ j hE) dig_clean
  · intro j; rw [line_zero,pow_one,← map_sub]; exact (ha j _).map _
  · intro j; rw [pow_one]; exact (hb j _).map _

end Input
end Rail
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
