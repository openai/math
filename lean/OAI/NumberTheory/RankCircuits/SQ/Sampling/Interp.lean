module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Screen
public import OAI.NumberTheory.EllipticRank.Dense.Path
public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open NSA Growth HX HX.Obj
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {X : C.Obj}

namespace Panel

variable {p : Panel} {ρ : p.hue → (X ⟶ₕ X)}

def Etched (p : Panel) : Prop :=
  ∀ i j : HFin p.m, i ≠ j → p.unit (p.nat (hval i) - p.nat (hval j))

instance : Nonempty (HFin p.m) := by standardize; infer_instance

/-- Interpolation for a single replacement. -/
theorem Screen.pick (h : p.Screen ρ) (etch : p.Etched) (mm : G.Mod p.m)
    (U : X.Sub) (a b c : p.hue) {ε}
    (cc : p.noise ρ U c ≤ ε) :
    ∃ i : HFin p.m,
      (G.res p.m - 1) * (p.noise ρ U (a+c*b) - G.res p.m * (ε + ε)) ≤
        G.res p.m * p.noise ρ U (a+p.nat (hval i)*b) := by
  have := G.small_hFin mm
  have := h.legal
  have stable (i : HFin p.m) (W) : (ρ (p.nat (hval i))).image W ≤ W :=
    Sub.leak_eq_zero.mp <| h.digits W _ _ mm (by
      standardize
      exact i.isLt.trans (Nat.lt_two_pow_self))
  let child (i : HFin p.m) := ρ (a+p.nat (hval i)*b)
  have q := Pencil.eval U U (ρ a) (ρ b) _ stable (by
      intro i j e; rw [← h.sub]; exact (h.bijective (etch i j e)).1)
    child (fun i => by simp [child,h.add,h.mul]) (ρ c) (G.res p.m * (ε + ε)) (by
      intro s _
      refine (Pencil.roughNoise U U child _ _ (fun i => h.comm c _) s).trans ?_
      have pos := G.small_card_pos (HFin p.m)
      rw [hcard_hFin] at pos ⊢
      exact mul_le_mul_of_nonneg_left (add_le_add cc cc) pos.le)
  rw [hcard_hFin, ← h.mul, ← h.add] at q
  obtain ⟨i,g⟩ := Legal.exists_max (f := fun i => ((child i).image U).leak U) (by legal)
  refine ⟨i,q.trans ?_⟩
  have s := Scale.sum_mono (by legal) (by legal) g
  rw [Scale.sum_const,hcard_hFin] at s
  exact s

private theorem speed {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y j d m E : R} (nn : 0 ≤ E) (jp : 0 ≤ j) (jd : j ≤ d) (dm : d+2 < m)
    (pos : 0 < (j+1)*x - (d-j)*(m*E))
    (h : (m-1)*(x-E) ≤ m*y) :
    (j+1)*x - (d-j)*(m*E) <
    (j+1+1)*y - (d-(j+1))*(m*E) := by
  have mp : 0 < m := by linarith
  have xp : 0 < x := pos_of_mul_pos_right
    (show 0 < (j+1)*x from lt_of_le_of_lt
      (mul_nonneg (sub_nonneg.mpr jd) (mul_nonneg mp.le nn)) (sub_pos.mp pos)) (by linarith)
  apply (mul_lt_mul_iff_right₀ mp).mp
  have win : 0 < (m-j-2)*x := mul_pos (by linarith) xp
  have e : 0 ≤ (m*m-(j+2)*(m-1))*E := mul_nonneg
    (sub_nonneg.mpr (by gcongr <;> linarith)) nn
  linear_combination win + e + (j+2)*h

theorem m_mod {G : Scale} (d : G.Mod p.d) : G.Mod p.m := by
  unfold m; push_cast; trop

theorem Screen.spread [G.Pocket] (h : p.Screen ρ) (etch : p.Etched) (v : p.vivid)
    (kd : G.Mod p.d)
    (U : X.Sub) {ε} (nn : 0 ≤ ε) (low : ∀ i, p.noise ρ U (p.color i) ≤ ε)
    (x : p.hue) :
    p.noise ρ U x ≤ G.res p.d * (G.res p.m * (G.res p.m * (ε+ε))) := by
  obtain ⟨next,t⟩ := p.transition
  have mm := m_mod kd
  have := G.small_hFin kd
  have := G.small_hFin mm
  have : G.Small (HFin (p.d+1)) := G.small_hFin (by push_cast; trop)
  have := G.pocket_fun (HFin p.d) (HFin p.m) (hlog_card_mod _ _)
  have := h.legal
  let ok (s : p.State) := ifst s ≤ p.d ∧ p.ready (ifst s) (isnd s)
  let grade (s : p.State) := p.d - ifst s
  let E := G.res p.m * (ε+ε)
  let J (k : ℕˢ) := G.res (↑(min k p.d))
  have lj : Legal J := by
    refine Scale.legal_res_of_mod (by legal) (fun k => ?_)
    have : 0 ≤ ((min k p.d : ℕˢ) : ℝˢ) ∧ ((min k p.d : ℕˢ) : ℝˢ) ≤ p.d := by
      standardize; exact_mod_cast And.intro (Nat.zero_le _) (min_le_right ..)
    trop only [this,kd]
  let merit (s : p.State) (_ : ok s) :=
    (J (ifst s) + 1)*p.noise ρ U (isnd s) - (G.res p.d-J (ifst s))*(G.res p.m*E)
  have root : ok (ipair 0 x) := by
    have : 0 ≤ p.d := by standardize; omega
    simpa [ok,this] using p.start v x
  suffices merit _ root ≤ 0 by
    have : J 0 = 0 := by simp [J]
    simpa [merit,E,this] using ‹merit _ root ≤ 0›
  refine NSA.Dense.descend p.d next grade ok merit ?_ _ root
    (by unfold grade; standardize; simp)

  intro s os pos
  rcases os.1.lt_or_eq with g | g
  · obtain ⟨i,a,b,e,r⟩ := t s g os.2
    obtain ⟨j,f⟩ := h.pick etch mm U a b _ (low i)
    obtain ⟨k,o,l⟩ := r j
    have jd : ifst s + 1 ≤ p.d := by standardize with g; omega
    refine ⟨j, ⟨k.symm ▸ jd, o⟩, ?_, ?_⟩
    · unfold grade; rw [k]; standardize with g; omega
    rw [l,e] at f
    dsimp only [merit]
    have bs : 0 ≤ (↑(ifst s : ℕˢ) : ℝˢ) ∧ (↑(ifst s : ℕˢ) : ℝˢ) ≤ p.d := by standardize with g; exact_mod_cast (And.intro (Nat.zero_le _) g.le)
    have eq : J (ifst s+1) = J (ifst s)+1 := by
      unfold J; rw [min_eq_left jd,min_eq_left g.le]; push_cast; rtrop
    rw [k,eq]
    refine speed (E:=E) ?_ ?_ ?_ ?_ pos f
    · unfold E
      apply mul_nonneg _ (add_nonneg nn nn); unfold m; push_cast; rtrop
    · unfold J; rw [min_eq_left g.le]; rtrop
    · unfold J; rw [min_eq_left g.le]; rtrop
    · unfold m; push_cast; rtrop
  · exfalso
    obtain ⟨n,b,e⟩ := p.finish (by rw [← g]; exact os.2)
    dsimp only [merit] at pos
    rw [← e,h.digits U n (p.m*p.d+1) (by push_cast; trop) (by
      standardize with b
      refine lt_of_le_of_lt b ?_
      rw [pow_succ,pow_mul]
      exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_lt (by push_cast; exact lt_mul_of_one_lt_right (by positivity) (by decide))),g] at pos
    simp [J] at pos

theorem Screen.spread_tiny [G.Pocket] (h : p.Screen ρ) (etch : p.Etched) (v : p.vivid)
    {s : Scale} (sg : s ≤ G) (sd : s.Mod p.d)
    (U : X.Sub) (low : ∀ i, s.Tiny (p.noise ρ U (p.color i)))
    (x : p.hue) :
    s.Tiny (p.noise ρ U x) := by
  have kd : G.Mod p.d := by trop only [sg,sd]
  have mm : s.Mod p.m := m_mod sd
  have := h.legal
  have := G.small_hFin kd
  have nn (x) : 0 ≤ p.noise ρ U x := Sub.leak_nonneg _ _
  obtain ⟨ε,pos,t,b⟩ : ∃ ε : G.R, 0 ≤ ε ∧ s.Tiny ε ∧ ∀ i, p.noise ρ U (p.color i) ≤ ε := by
    rcases isEmpty_or_nonempty (HFin p.d) with _ | _
    · exact ⟨0,le_rfl,by rtrop only [sg],fun i => isEmptyElim i⟩
    · obtain ⟨i,b⟩ := Legal.exists_max (f := fun i => p.noise ρ U (p.color i)) (by legal)
      exact ⟨_,nn _,low i,b⟩
  rtrop only [h.spread etch v kd U pos b x,nn x,sg,t,sd,mm]

end Panel

end OAI.NumberTheory.RankCircuits.SQ.Sampling
