module
public import OAI.NumberTheory.RankCircuits.Weave.Intervals
public import OAI.NumberTheory.RankCircuits.Lens.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096


namespace Slot

variable {s m l r : Slot}

theorem RadSub.then_sub (h : l.RadSub m) (k : m.RadSub s) : l.RadSub s :=
  ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩

theorem RadSub.trim_eq_self (h : l.RadSub s) : s.trim l.a l.b = l :=
  (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
    ((s.trim_t ..).trans h.t.symm)

/-- Two-way radial partition. -/
@[internal,trop_unfold] def Sisters (m l r : Slot) :=
  l.a = m.a ∧ l.b = r.a ∧ r.b = m.b ∧ l.t = m.t ∧ r.t = m.t

theorem Sisters.left (p : m.Sisters l r) : l.RadSub m :=
  ⟨p.1.ge,by rw [p.2.1, ←p.2.2.1]; exact r.lt.le,p.2.2.2.1⟩

theorem Sisters.right (p : m.Sisters l r) : r.RadSub m :=
  ⟨by rw [←p.1,←p.2.1]; exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩

theorem Sisters.mu (p : m.Sisters l r) : l.mu + r.mu = m.mu := by
  rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]

theorem Sisters.nu (p : m.Sisters l r) : l.nu + r.nu = m.nu := by
  rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]

variable {G : Scale}

/-- Statistic, additive through g under radial partitions of subarcs of s. -/
structure RadMass (s : Slot) (g : Scale) (F : Slot → G.R) : Prop where
  legal : Legal F
  sisters {m l r : Slot} : m.RadSub s → m.Sisters l r →
    (F l).val + (F r).val =ₐ[g.v] (F m).val

def radCDF (s : Slot) (F : Slot → G.R) (x : ℝˢ) :=
  if s.a < x then F (s.trim s.a x) else 0

@[legal] theorem legal_radCDF : Legal (@radCDF G) := by unfold radCDF; legal

theorem radCDF_a (s : Slot) (F : Slot → G.R) : s.radCDF F s.a = 0 := by simp [radCDF]
theorem radCDF_b (s : Slot) (F : Slot → G.R) : s.radCDF F s.b = F s := by
  rw [radCDF, ite_eq_left s.lt, (RadSub.refl s).trim_eq_self]

namespace RadMass
variable {g : Scale} {F E : Slot → G.R}

theorem congr (h : s.RadMass g F) (q : ∀ t, t.RadSub s → (F t).val =ₐ[g.v] (E t).val)
    (le : Legal E := by legal) : s.RadMass g E where
  legal := le
  sisters hm p := by
    trop only [h.sisters hm p,q _ hm,q _ (p.left.then_sub hm),q _ (p.right.then_sub hm)]

theorem add (h : s.RadMass g F) (k : s.RadMass g E) :
    s.RadMass g (fun t => F t + E t) where
  legal := by have f : Legal F := h.legal; have e : Legal E := k.legal; legal
  sisters m p := by rtrop only [h.sisters m p,k.sisters m p]

theorem sub (h : s.RadMass g F) (k : s.RadMass g E) :
    s.RadMass g (fun t => F t - E t) where
  legal := by have f : Legal F := h.legal; have e : Legal E := k.legal; legal
  sisters m p := by rtrop only [h.sisters m p,k.sisters m p]

theorem mul (h : s.RadMass g F) {c : G.R} (mc : g.Mod c) :
    s.RadMass g (fun t => c*F t) where
  legal := by have f : Legal F := h.legal; legal
  sisters m p := by
    rw [←Scale.R.val_add, ←mul_add, AlmostEq, ←Scale.R.val_sub, ←mul_sub]
    rtrop only [h.sisters m p,mc]

theorem increment (h : s.RadMass g F) (t : m.RadSub s) :
    (s.radCDF F m.b).val - (s.radCDF F m.a).val =ₐ[g.v] (F m).val := by
  have b := t.1.trans_lt m.lt
  rw [radCDF,ite_eq_left b]
  rcases t.1.eq_or_lt with a|a
  · rw [←a, radCDF_a, a, t.trim_eq_self]; rtrop
  rw [radCDF,ite_eq_left a]
  obtain ⟨x,y⟩ := Cell.trim (s:=s) ⟨le_rfl,a.le,m.lt.le.trans t.2.1⟩ a
  obtain ⟨u,v⟩ := Cell.trim (s:=s) ⟨le_rfl,b.le,t.2.1⟩ b
  have p : (s.trim s.a m.b).Sisters (s.trim s.a m.a) m :=
    ⟨x.trans u.symm,y,v.symm,by rw [trim_t,trim_t],by rw [trim_t,t.t]⟩
  trop only [h.sisters (RadSub.trim ..) p]

variable {I : NSA.Obj} [Testable I]

theorem sumOn_le (h : s.RadMass g F) (n : ∀ t, t.RadSub s → (0 : ℝˢ) ≤ₐ[g.v] (F t).val)
    (A : HFinset I) [G.Light A] (v : I → Slot)
    (small : g.Mod (HFinset.card A))
    (sub : ∀ i ∈ A, (v i).RadSub s)
    (disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i).Apart (v j))
    (lv : Legal v := by legal) :
    (Scale.sumOn A (fun i => F (v i))).val ≤ₐ[g.v] (F s).val := by
  have lf : Legal F := h.legal
  have mono x y (a : s.a ≤ x) (b : x ≤ y) (c : y ≤ s.b) :
      (s.radCDF F x).val ≤ₐ[g.v] (s.radCDF F y).val := by
    rcases b.eq_or_lt with rfl|d
    · trop
    obtain ⟨i,j⟩ := Cell.trim (s:=s) ⟨a,b,c⟩ d
    have e := h.increment (RadSub.trim s x y)
    rw [i,j] at e
    trop only [e,n _ (RadSub.trim s x y)]
  have q := IntervalBudget.residue A (fun i => (v i).a) (fun i => (v i).b)
    (fun i => F (v i)) (s.radCDF F) s.lt.le small mono
    (fun i m => ⟨(sub i m).1,(v i).lt,(sub i m).2.1⟩)
    (fun i m => by trop only [h.increment (sub i m)]) disj
  simpa [radCDF_a, radCDF_b] using q

theorem sum_le (h : s.RadMass g F) (n : ∀ t, t.RadSub s → (0 : ℝˢ) ≤ₐ[g.v] (F t).val)
    [G.Small I] (v : I → Slot)
    (small : g.Mod (hcard I))
    (sub : ∀ i, (v i).RadSub s)
    (disj : ∀ i j, i ≠ j → (v i).Apart (v j))
    (lv : Legal v := by legal) :
    (Scale.sum (fun i => F (v i))).val ≤ₐ[g.v] (F s).val :=
  let _ := G.small_hFinite I
  h.sumOn_le n (HFinset.univ I) v (by simpa using small)
    (fun i _ => sub i) (fun i _ j _ => disj i j)

end RadMass
end Slot
end OAI.NumberTheory.RankCircuits.Square
