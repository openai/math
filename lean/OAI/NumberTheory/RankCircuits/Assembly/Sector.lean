module

public import OAI.NumberTheory.RankCircuits.Assembly.Realize
public import OAI.NumberTheory.RankCircuits.Square.STA.Halves

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Square.Slot

open NSA Growth Assembly

set_option synthInstance.maxSize 4096


variable (s : Slot)

lemma cover : fence (hlog s.a) s.ell = s.I := by
  apply HB.ext
  · rw [fence.a s.ell_pos]
    standardize; exact Real.exp_log s.pos
  · rw [fence.b s.ell_pos]
    standardize; rw [Band.ell_eq, add_sub_cancel,Real.exp_log s.pos']

open scoped Classical in
/-- With restricted band if contained. -/
@[internal] def scopeBand (J : HB) : Slot :=
  if h : J.b ≤ 2*J.a then mk J s.t s.t_pos h else s

lemma scope_t (J) : (s.scopeBand J).t = s.t := by
  unfold scopeBand
  split
  · simp
  · rfl

lemma scope_I {J} (h : J ⊆ s.I) : (s.scopeBand J).I = J := by
  rw [scopeBand,dite_eq_left (show J.b ≤ 2*J.a by trop [HB.subset.mp h]), I_mk]

lemma scope_le {J} (h : J ⊆ s.I) : s.scopeBand J ≤ s := by
  rw [le_def,s.scope_I h,s.scope_t]
  exact ⟨h,le_rfl⟩

variable {n : ℕˢ}

@[internal] def threadWidth (n : ℕˢ) := s.ell / (n : ℝˢ)

@[internal] def rim (i : HFin n) := hlog s.a + (hval i:ℝˢ)*s.threadWidth n

/-- i-th log-sector. -/
@[internal] def sector (i : HFin n) := s.scopeBand (fence (s.rim i) (s.threadWidth n))


/-- Prefix. Used when 1 ≤ k ≤ n. -/
@[internal] def spool (n : ℕˢ) (k : ℝˢ) :=
  s.scopeBand (fence (hlog s.a) (k*s.threadWidth n))

lemma val_bounds (i : HFin n) : 0 ≤ (hval i:ℝˢ) ∧ (hval i:ℝˢ)+1 ≤ n := by
  standardize
  exact ⟨by positivity,by exact_mod_cast i.isLt⟩

lemma thread_pos (p : 0 < (n:ℝˢ)) : 0 < s.threadWidth n :=
  div_pos s.ell_pos p

lemma sector_pos (i : HFin n) : 0 < s.threadWidth n :=
  s.thread_pos (by trop [val_bounds i])

lemma sector_sub (i : HFin n) :
    fence (s.rim i) (s.threadWidth n) ⊆ s.I := by
  rw [← s.cover]
  apply fence.subset (s.sector_pos i) (by unfold rim; trop [s.sector_pos i,val_bounds i])
  have : ((hval i:ℝˢ)+1)*s.threadWidth n ≤ s.ell := by
    apply (mul_le_mul_of_nonneg_right (val_bounds i).2 (s.sector_pos i).le).trans
    exact le_of_eq (mul_div_cancel₀ _ (by trop [val_bounds i]))
  rwa [rim,add_assoc,← add_one_mul,add_le_add_iff_left]

lemma sector_I (i : HFin n) :
    (s.sector i).I = fence (s.rim i) (s.threadWidth n) := s.scope_I (s.sector_sub i)

lemma sector_t (i : HFin n) : (s.sector i).t = s.t := s.scope_t _

lemma sector_ell (i : HFin n) : (s.sector i).ell = s.ell / (n : ℝˢ) := by
  rw [ell,s.sector_I,fence.ell (s.sector_pos i)]
  rfl


lemma sector_le (i : HFin n) : s.sector i ≤ s := s.scope_le (s.sector_sub i)

lemma sector_mu (i : HFin n) : (s.sector i).mu = s.mu / (n:ℝˢ) := by
  rw [mu,sector_t,sector_ell,mu,mul_div_assoc]

lemma sector_posn (i : HFin n) :
    s.a ≤ (s.sector i).a ∧ (s.sector i).b ≤ s.b :=
  HB.subset.mp ((Slot.le_def ..).mp (s.sector_le i)).1

variable {g : Scale}

lemma sector_good (hs : s.Good g) (h : g.Mod n) (i : HFin n) :
    (s.sector i).Good g := by
  rw [Good, Mod, sector_ell, sector_t]
  trop [s.sector_posn i,val_bounds i]

lemma spool_t (k : ℝˢ) : (s.spool n k).t = s.t := s.scope_t _

variable {k : ℝˢ}

lemma spool_sub (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) :
    fence (hlog s.a) (k*s.threadWidth n) ⊆ s.I := by
  rw [← s.cover]
  have p := s.thread_pos (n:=n) (by trop)
  apply fence.subset (by trop) le_rfl
  rw [add_le_add_iff_left]
  apply (mul_le_mul_of_nonneg_right b p.le).trans
  exact le_of_eq (mul_div_cancel₀ _ (by trop))

lemma spool_I (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) :
    (s.spool n k).I = fence (hlog s.a) (k*s.threadWidth n) :=
  s.scope_I (s.spool_sub a b)

lemma spool_le (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) : s.spool n k ≤ s :=
  s.scope_le (s.spool_sub a b)


lemma spool_ell (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) : (s.spool n k).ell = k*s.threadWidth n := by
  rw [ell,s.spool_I a b]
  exact fence.ell (by trop [s.thread_pos (n:=n) (by trop)])

lemma spool_good (hs : s.Good g) (h : g.Mod n) (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) :
    (s.spool n k).Good g := by
  rw [Good, Mod,s.spool_ell a b, spool_t, threadWidth]
  trop [HB.subset.mp ((le_def ..).mp (s.spool_le a b)).1]

lemma spool_mu (a : 1 ≤ k) (b : k ≤ (n:ℝˢ)) :
    (s.spool n k).mu = s.mu / (n:ℝˢ)*k := by
  rw [mu,mu,s.spool_ell a b,spool_t,threadWidth]; ring

lemma spool_full (h : 1 ≤ (n:ℝˢ)) : s.spool n n = s := by
  apply ext _ (s.spool_t _)
  rw [s.spool_I h le_rfl, threadWidth, mul_div_cancel₀ _ (by trop), s.cover]

lemma spool_start (i : HFin n) (h : (hval i:ℝˢ) = 0) :
    s.spool n 1 = s.sector i := by
  simp only [spool,sector,rim,h,zero_mul,add_zero,one_mul]


lemma spool_halves (i : HFin n) (h : 1 ≤ (hval i:ℝˢ)) :
    (s.spool n ((hval i:ℝˢ)+1)).Halves (hexp (s.rim i)) (s.spool n (hval i)) (s.sector i) := by
  have v := val_bounds i
  have si := s.spool_I h (show (hval i:ℝˢ) ≤ n by trop)
  have sj := s.spool_I (by trop) v.2
  have p := s.sector_pos i
  have pi' : 0 < (hval i:ℝˢ)*s.threadWidth n := by trop
  have pj : 0 < ((hval i:ℝˢ)+1)*s.threadWidth n := by trop
  constructor <;>
    simp only [a,b,si,sj,s.sector_I,fence.a pi',fence.a pj,fence.a p,
      fence.b pi',fence.b pj,fence.b p,rim,spool_t,sector_t]
  rw [add_one_mul,add_assoc]
