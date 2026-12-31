module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef.Cook

/-! Producing the artifact on a higher rig. -/


noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
open Wall AG Ordnance Filter

variable {V I : Type*} [Fintype V] [LinearOrder I] [OrderTop I] [Fintype I]
  {J : Type*} [LinearOrder J] [Fintype J]
  {R : Roster} {S : Shape R} {A : Ordnance S}
  {X Y : A.Rig} {w : Bean X.Fingers V I} {f : Flare I} {r : Riff X}
  (a : Chef w f J) (k : r.Keys Y) (n : ℕ) (L : V → X.Chord)

private lemma price (z : X.Fingers) (b : w.Node) :
    a.tariff z b = a.k.x z (w.F.idx b) * a.u := by
  rw [tariff,blend,Kettle.x,Bean.blend,Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by
    rw [mul_assoc,div_mul_cancel₀ _ a.u_pos.ne']
    rfl

private lemma scale_eq (d) : a.scale d = (a.toast k n).stretch d := by
  cases d <;> rfl

private lemma cooked {d z} (h : (a.toast k n).Thin d z) (x) :
    ∃ b, a.Receipt d (k.a.drop z) x b
      (a.money * (a.toast k n).profit z (some x)) := by
  obtain ⟨b,q⟩ := h.reply x
  have tick : a.time d x = (a.toast k n).tick d (idx x) * a.u := by
    rw [time,a.scale_eq k n]; rfl
  have sale (v) : a.dose x * (v * a.u) = a.money * (f.mul x.2 * v) := by
    simp only [dose,money,mul_assoc]
    rw [← mul_assoc (f.mul _),mul_comm _ a.u]
  refine ⟨b, ?_, fun v => ?_, ?_, fun e => ?_⟩
  · rw [tick,← mul_assoc]; exact q.near
  · rw [tick]; exact q.bill _
  · intro tax
    obtain ⟨v,rfl⟩ : ∃ v, tax = v * a.u := ⟨_,(div_mul_cancel₀ _ a.u_pos.ne').symm⟩
    rw [price,← add_mul,← zero_mul a.u,← max_mul_of_nonneg _ _ a.u_pos.le,sale,tick,
      ← mul_assoc 3 _ a.u]
    intro s t
    simp only [mul_left_inj' a.u_pos.ne',mul_le_mul_iff_of_pos_right a.u_pos] at s t
    exact mul_le_mul_of_nonneg_left (q.earn v s t) a.pos.le
  · refine ⟨(q.fair e).1,?_⟩
    rw [price,sale,(q.fair e).2,(q.fair e).1]
    rfl

variable {a k L} {p : Album A} {U : r.Labels} {H : X.Chord}
    {M : Drink I J → X.Chord} {t : ℝ}

public theorem Permit.banquet (per : a.Permit r t L M) (club : A.Klavier)
    (hr : r.Works p w L H) (good : r.WellRead U) :
    ∃ᶠ Y in atTop, ∃ (e : X.Arrow Y), ∃ P, a.Banquet p r U L M (r.waste p U / t^S.dim) e P := by
  have := club.directed
  have : Nonempty A.Rig := ⟨X⟩
  rw [frequently_atTop]
  intro Z
  obtain ⟨Y,⟨k,on⟩,le⟩ := ((hr.keys good).and (eventually_ge_atTop Z)).exists
  obtain ⟨n,hn,large⟩ : ∃ n : ℕ, 0 < n ∧ ∀ d, 2*a.m.credit d * a.B * r.boost ≤ n :=
    ((eventually_gt_atTop 0).and (eventually_all.mpr fun _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))).exists
  have : (atTop : Filter Y.Above).NeBot := club.many (u := a.money)
  have c := per.funds club on large
  have echoes := on.echo a.pos a.cash_money hr.bound le_rfl hr.cash
  rw [on.top a.pos] at echoes
  obtain ⟨i,⟨read,val⟩,low,loss,echo,_,seen⟩ :=
    (c.valid_pot.and (c.worth.and ((per.loss hr on hn c.toWellMade).and
      (echoes.and ((on.earn a.pos a.cash_money).paid.fee c.valid))))).exists
  let e := k.openArrow i
  have eq : e.chime ∘ M = fun d => k.chord (M d) i :=
    funext fun _ => (k.chord_apply ..).symm
  refine ⟨i.val,le.trans i.property,e,(a.toast k n).pot (Y.till a.money) i,
    ?_,?_,⟨_,echo,?_⟩,?_⟩
  · rw [eq]; exact val
  · intro y d occ x
    rw [read.share]
    exact cooked _ _ _ (read.occurs occ).2 _
  · intro y d occ
    obtain ⟨gate,thin⟩ := read.occurs occ
    obtain ⟨b,r0,high⟩ := thin.far
    rw [seen y,a.scale_eq k n]
    let z := (Y.till a.money).look i y
    refine high.trans ((on.broad z _ r0).trans (le_of_eq ?_))
    change _ = _ * (a.money * (k.good z / a.money))
    rw [mul_div_cancel₀ _ a.pos.ne']
    rw [gate_eq] at gate
    change 0 < _ * (k.good z / a.money) at gate
    rw [(on.cut z).resolve_right (by rintro h; simp [h] at gate)]
  · rw [eq]
    intro hc dim
    have g := low _ hc dim _ loss
    rw [horizon,k.chord_apply] at g
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
