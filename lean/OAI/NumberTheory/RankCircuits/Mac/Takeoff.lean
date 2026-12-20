module
public import OAI.NumberTheory.RankCircuits.Leaf.NormalSum
public import OAI.NumberTheory.RankCircuits.Mac.Contracts
public import OAI.NumberTheory.RankCircuits.Mac.Barrier
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable {D : Instrument E V} {p : Permit} {S X : V.Pt}

theorem Trail.liftOff (h : D.Trail p S X) (lift : D.LiftOff S)
    (cool : D.Cooling) : D.LiftOff X := by
  intro f g hfg a ha
  obtain ⟨Y,Z,hy,hz,d,t⟩ := lift hfg ha
  obtain ⟨Y',Z',y₁,y₂,z₁,z₂,d',t'⟩ :=
    h.passengers (D.fire f) (D.fire g)
      (fun _ _ _ _ => ⟨cool ..,cool ..⟩) Y Z a
  refine ⟨Y',Z',?_,?_,d'.trans d,t'.trans t⟩
  · unfold CheapSpark debt at hy ⊢; cash only [hy,y₁,y₂,Y'.d_nonneg X]
  · unfold CheapSpark debt at hz ⊢; cash only [hz,z₁,z₂,Z'.d_nonneg X]

theorem Trade.lower {q Y f c} (t : D.Trade S) (h : D.Trail p S X) (fr : p.Fresh f)
    (y : D.Fired q S (.burn f c) Y) : -2 ≤ debt E f X Y := by
  have r := t h fr ((Tag.ok_burn ..).mp y.ok).1.swing y y 1 (.inl rfl)
  rw [Fuel.sigma_self, Scale.res_zero, Pt.d_self] at r
  cash

theorem Trail.spark_full (h : D.Trail p S X) {f : Fuel} (ok : f.OK) :
    D.Fired (.all p.retire) S (.burn f 1) (D.spark f X) :=
  (h.mono (p.le_all le_rfl)).fired_spark (by simp [ok,burnOK_one])

theorem Trade.spark_vs {f : Fuel} (t : D.Trade S) (h : D.Trail p S X) (fr : p.Fresh f)
    (ok : f.OK) (Y) :
    -2 + (D.spark f X).d Y ^ 2 ≤ 2 * D.fire f Y + debt E f X Y := by
  have lo := t.lower h fr (h.spark_full ok)
  unfold debt at lo ⊢
  cash [D.spark_gap f X Y,(D.fire f).nonneg (D.spark f X)]

private theorem spark_cheap (l : D.LiftOff X) {f : Fuel} (ok : f.OK) :
    D.CheapSpark f X (D.spark f X) := by
  obtain ⟨Y,_,hy,_⟩ := l ok.swing (a:=0) (by rtrop)
  unfold CheapSpark debt at hy ⊢
  cash [D.spark_gap f X Y]

private theorem spark_debt (l : D.LiftOff X) {f : Fuel} (ok : f.OK) :
    debt E f X (D.spark f X) ≤ topS.res (U^1620) := by
  have h := spark_cheap l ok
  unfold CheapSpark at h
  cash [(D.fire f).nonneg (D.spark f X)]

private theorem close (t : D.Trade S) (h : D.Trail p S X)
    {f Y} (fr : p.Fresh f) (ok : f.OK) (cheap : D.CheapSpark f X Y) :
    (D.spark f X).d Y ≤ topS.res (U ^ 812) := by
  have := (t.spark_vs h fr ok Y).trans cheap
  xrtrop

private theorem form {f : Fuel} (ok : f.OK) :
    |topS.res (f.debit E) / 2 - f.base E| ≤ topS.res (2 * W^5) := by
  xrtrop [f.debit_nominal E ok]

private theorem root {s d : topS.R} (ps : 0 ≤ s) (pd : 0 ≤ d)
    (b : s^2 ≤ d^2 + s^2 / topS.res (U^60) + topS.res (U^1622)) :
    s ≤ d + (s / topS.res (U^55) + topS.res (U^820)) := by
  xrtrop [s+d,s-d]


private theorem eps_le {s : ℝˢ} (p : 0 ≤ s) (m : topS.Mod s) :
    topS.res s / topS.res (U^55) + 2 * topS.res (U^820) ≤
      topS.res (s/U^50 + U^840) := by xrtrop

variable {f g : Fuel}

private theorem cold_step (t : D.Trade S) (h : D.Trail p S X)
    (l : D.LiftOff X) (fr : p.Fresh f) (sg : f.Swing g)
    {q Y b} (y : D.Fired q S (.burn g b) Y)
    (cold : ∀ i a b, f.Has i a → g.Has i b → b ≤ a) :
    topS.res (f.sigma g) ≤ (D.spark f X).d Y + topS.res (f.sigma g/U^50 + U^840) := by
  have p := f.sigma_nonneg g; have m := sg.sigma_bound
  have r := t h fr sg (h.spark_full sg.left) y 0 (.inr ⟨rfl,cold⟩)
  rw [zero_mul,add_zero] at r
  have b := spark_debt l sg.left
  have bound : topS.res (U^1620) + 4 ≤ topS.res (U^1622) := by rtrop only
  have k := root (s:=topS.res (f.sigma g)) (by rtrop only [p,m]) ((D.spark f X).d_nonneg Y)
    (by cash only [b,r,bound])
  cash only [k,eps_le p (by trop only [p,m]),show 0 ≤ topS.res (U^820) by rtrop only]

private theorem fresh (fr : p.Fresh f) (sg : f.Swing g) : p.Fresh g :=
  fun _ u => fr _ ((sg.uses _).mpr u)

private theorem motion_lo (t : D.Trade S) (h : D.Trail p S X)
    (l : D.LiftOff X) (fr : p.Fresh f) (sg : f.Swing g) :
    topS.res (f.sigma g) ≤ (D.spark f X).d (D.spark g X)
      + (topS.res (f.sigma g) / topS.res (U^55) + topS.res (U^820)) := by
  have r := t h fr sg (h.spark_full sg.left) (h.spark_full sg.right) 1 (.inl rfl)
  apply root (by rtrop only [f.sigma_nonneg g, sg.sigma_bound]) (Pt.d_nonneg ..)
  have bound : 2*topS.res (U^1620) + 4 ≤ topS.res (U^1622) := by rtrop only
  cash only [spark_debt l sg.left,spark_debt l sg.right,r,bound]

private theorem motion (t : D.Trade S) (h : D.Trail p S X)
    (l : D.LiftOff X) (fr : p.Fresh f) (sg : f.Swing g) :
    |(D.spark f X).d (D.spark g X) - topS.res (f.sigma g)| ≤
      topS.res (f.sigma g/U^50 + U^840) := by
  obtain ⟨Y,Z,hy,hz,r,_⟩ := l sg (a:=0) (by rtrop)
  cash [motion_lo t h l fr sg,
    eps_le (f.sigma_nonneg g) (by trop [sg.sigma_bound,f.sigma_nonneg g]),
    close t h fr sg.left hy, close t h (fresh fr sg) sg.right hz,
    show 2*topS.res (U^812) ≤ topS.res (U^820) by rtrop,
    (D.spark f X).d_triangle Y (D.spark g X),Y.d_triangle Z (D.spark g X), Z.d_comm (D.spark g X),
    show 0 ≤ topS.res (U^820) by rtrop]

private theorem normal_hi (t : D.Trade S) (h : D.Trail p S X)
    (l : D.LiftOff X) (fr : p.Fresh f) (sg : f.Swing g) {a}
    (ha : |a| ≤ topS.res (U^930)) :
    (D.spark f X).tail (D.spark g X) a ≤
      Normal.rtail (topS.res (f.sigma g)) a + topS.res (U^870) := by
  obtain ⟨Y,Z,hy,hz,_,r⟩ := l sg ha
  cash [close t h fr sg.left hy, close t h (fresh fr sg) sg.right hz,
    show topS.res (U^868) + 2*topS.res (U^812) ≤ topS.res (U^870) by rtrop,
    (D.spark f X).abs_tail_sub (D.spark g X) Y Z a]


private theorem dual
    {s d a b c e k : topS.R}
    (sp : 0 ≤ s) (sm : s ≤ topS.res (10*T))
    (lo : s ≤ d + (s / topS.res (U^55) + topS.res (U^820)))
    (dsq : a^2+b^2 = d^2 + k)
    (ssq : c^2+e^2 = s^2 + k)
    (ap : 0 ≤ a) (bp : 0 ≤ b)
    (em : e ≤ topS.res (U^931))
    (hi : b ≤ e + topS.res (U^870)) :
    c ≤ a + topS.res (U^905) := by
  have p : b^2-e^2 ≤ topS.res (U^1802) := by
    xrtrop only [b+e,b-e,bp,em,hi]
  have q : s^2-d^2 ≤ topS.res (U^1802) := by
    xrtrop only [s+d,s-d,lo,sp,sm]
  have t : 2*topS.res (U^1802) ≤ topS.res (U^905)^2 := by rtrop only
  cash only [c+a,c-a,p,q,dsq,ssq,ap,t,show 0 ≤ topS.res (U^905) by rtrop only]

theorem spark_tr (D : Instrument E V) (f X) : (D.spark f X).tr = X.tr := by
  simpa [spark,Weights.E_const] using
    ((D.fire f).stable Weights.unary).tr (fun _ => X)

/-- Suffices: mask trade for arbitrary history; trial pair at the seed only. -/
theorem launch_of_contracts (t : D.Trade S) (l : D.LiftOff S)
    (cool : D.Cooling) (mass : V.mass = 1) :
    D.Launch S where
  lower := by
    intro p X h f fr q Y c y
    have b := t.lower h fr y
    have k := form (E:=E) ((Tag.ok_burn ..).mp y.ok).1
    have : 1 + topS.res (2*W^5) ≤ topS.res (3*W^5) := by xrtrop only
    cash unfold [debt]
  upper := by
    intro p X h f fr ok
    have b := spark_cheap (h.liftOff l cool) ok
    have k := form (E:=E) ok
    have : topS.res (U^1620) / 2 + topS.res (2*W^5) ≤ topS.res (3*W^5) := by xrtrop only
    cash unfold [CheapSpark,debt]
  hot := by
    intro p X h r v fr hv u up um q Y c y
    let f := Fuel.one r v
    let g := Fuel.one r (v-u)
    have sg : f.Swing g :=
      (Fuel.swing_one ..).mpr ⟨by simpa, ((Tag.ok_burn ..).mp y.ok).1,by cash⟩
    have cold : ∀ i a b, f.Has i a → g.Has i b → b ≤ a := by
      intro i a b hf hg; simp [f,g] at hf hg; cash
    have b := cold_step t h (h.liftOff l cool) (by simpa [f]) sg y cold
    rwa [show f.sigma g = u from (Fuel.sigma_one ..).trans (by cash)] at b
  motion := by
    intro p X h f g fr sg
    exact motion t h (h.liftOff l cool) fr sg
  normal := by
    intro p X h f g fr sg a ha
    have k : D.LiftOff X := h.liftOff l cool
    have hi := normal_hi t h k fr sg ha
    have rev := normal_hi t h k (fresh fr sg) sg.symm (a:=-a) (by rwa [abs_neg])
    rw [Fuel.sigma_symm] at rev
    have lo := motion_lo t h k fr sg
    have e := (D.spark f X).tail_sum (D.spark g X) a
    rw [Pt.d_shift_sq,spark_tr,spark_tr,mass,mul_one,sub_self,mul_zero,add_zero] at e
    rw [abs_sub_le_iff]
    refine ⟨by cash only [hi,show topS.res (U^870) ≤ topS.res (U^905) by rtrop only], ?_⟩
    rw [sub_le_iff_le_add']
    have s : 0 ≤ topS.res (f.sigma g) ∧ topS.res (f.sigma g) ≤ topS.res (10*T) := by
      rtrop only [f.sigma_nonneg g,sg.sigma_bound]
    exact dual s.1 s.2 lo e (Normal.rtail_sum ..)
      (Pt.tail_nonneg ..) (Pt.tail_nonneg ..)
      ((Normal.rtail_le ..).trans (by rw [abs_neg]; rtrop only [ha,s])) rev

end OAI.NumberTheory.RankCircuits.Harp.Instrument
