module

public import OAI.NumberTheory.Langlands.LatticeModifications.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Tag
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Cheap

/-!
# Sponsoring maker scripts

If a horizontal width, radius and price can be afforded within
the trade rule, and horizontal mark lifts satisfy a coefficient-wise
inequality, apply Subunion to the maker descent equations. In
particular:

* `Trade.sponsor`: the maker equations alone imply eligibility, with
  no need to inspect or revise the history of a Script (important
  when joining or adding; the outcome of manipulations might not have
  a suitable certificate of eligibility in any obvious way).
* `Trade.award_cheap`: a quantitative estimate at the given width
  and radius only involving the *final* maker polynomial and degree,
  not the history. Uniformity here allows for general dial dimensions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab Filter _root_.Topology

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {m : Brocade S} {A : Ordnance S} {d : Dial S σ}
    {c : m.Seal A.D} {n : ℕ+}

lemma Counter.Healthy.fit (Q : Counter S σ) (h : Q.Healthy)
    {y u} {b : ℝ} (bounds : ∀ i, |b * u i| ≤ y i) :
    Q.cone.Fits (b • Q.hor u) (Q.hor y) := by
  rw [← map_smul,Fits,Le,Le,← map_sub,← map_neg,← map_sub]
  exact ⟨h.nn.mpr (h.hor_silver (sub_nonneg.mpr fun i => (le_abs_self _).trans (bounds i))),
    h.nn.mpr (h.hor_silver (sub_nonneg.mpr fun i => (neg_le_abs _).trans (bounds i)))⟩

lemma Brocade.Trade.live (h : m.Trade A c n) (g : A.Award d)
    (width : ∀ w, S.ValidWidth w → g.X.farm.hrz w ∈ g.X.farm.special.gd.weak)
    {U} (priced : m.Prices c n U g.X g.fee)
    {y : σ → ℝ} (hy : 0 ≤ y) (ny : y ≠ 0) {b : ℝ}
    (backs : S.Backs m.aperture (d.width y) b) :
    g.Q.Live (g.Q.hor y - b • g.Q.desk.v g.v) := by
  rw [Counter.Live, Counter.Silver,
    map_sub,map_smul,Counter.width_hor,Counter.width_v,smul_zero,sub_zero,
    map_sub,map_smul,Counter.fee_hor,Counter.fee_v,smul_neg,zero_sub,neg_neg,
    map_sub,map_smul,Counter.H_hor,Counter.H_v]
  exact ⟨⟨hy, g.fee_eff.effective.smul backs.1,
    backs.fund width h.pos (h.fund priced)⟩,ny⟩

lemma Ordnance.Award.Cheap.eligible {g : A.Award d} {t b y}
    (h : g.Cheap t b y) (hy : 0 ≤ y) : g.Q.dir.Eligible g.s := by
  rw [Cheap,← Counter.dir_old_vec] at h
  exact h.eligible (orthant_nn.mpr hy)

lemma Ordnance.Award.cover {g : A.Award d}
    (sum : g.v + g.w = (n:ℕ) • g.Q.desk.top) :
    Collapse.Dom g.Q.desk.top (g.w + g.v) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le n.2
  change (n:ℕ) = 1+k at h
  rw [add_comm,sum,h,add_smul,one_smul]
  exact .left ..

lemma Dial.Valid.small (dv : d.Valid) (κ : ℝ) (u : S.Panel → σ → ℝ)
    {y : σ → ℝ} (pos : ∀ i, 0 < y i) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ S.Backs κ (d.width y) b ∧ ∀ j i, |b * u j i| ≤ y i := by
  have hy := dv.valide (x:=y) (fun i => (pos i).le) (fun e => by
    obtain ⟨i⟩ := dv.nonempty
    exact (pos i).ne' (congrFun e i))
  obtain ⟨r,hr,h⟩ := Shape.Backs.compact κ (K:={d.width y}) isCompact_singleton (by simpa)
  have bounds : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ j i, |b * u j i| ≤ y i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    have c : ContinuousAt (fun b => |b * u j i|) 0 :=
      (continuousAt_id.mul continuousAt_const).abs
    exact c (ge_mem_nhds (by simpa using pos i))
  filter_upwards [Ioc_mem_nhdsGT hr, bounds.filter_mono nhdsWithin_le_nhds] with b hb hb'
  exact ⟨hb.1,h _ rfl b ⟨hb.1.le,hb.2⟩,hb'⟩

namespace Brocade

variable {p : Regalia S.Panel} {j : ℕ} {u : S.Panel → σ → ℝ}

/-- Subunion's quantitative budget applies using the trade
funding rule and coefficient-wise bounds in horizontal directions. -/
lemma Trade.cheap_of_star (h : m.Trade A c n) (g : A.Award d)
    (active : (A.alcove d).shelf.Active g.X)
    (width : ∀ w, S.ValidWidth w → g.X.farm.hrz w ∈ g.X.farm.special.gd.weak)
    {U} (priced : m.Prices c n U g.X g.fee)
    (sound : g.Q.desk.Sound g.s) (sum : g.v + g.w = (n:ℕ) • g.Q.desk.top)
    (star : g.Star p u) (hg : p.Homog j)
    {y : σ → ℝ} (hy : 0 ≤ y) (ny : y ≠ 0)
    {b : ℝ} (pos : 0 < b) (backs : S.Backs m.aperture (d.width y) b)
    (bounds : ∀ j i, |b * u j i| ≤ y i) :
    g.Cheap (Subunion.tag p j) b y := by
  let z : Subunion.Post p g.Q.desk := ⟨fun i => g.Q.hor (u i), g.w, g.v⟩
  rcases star with ⟨win,other⟩
  rw [Counter.npoly_zero] at win other
  have holds : z.Holds g.s := ⟨other,win⟩
  have health : g.Q.Healthy := active.healthy
  exact holds.cheap g.Q.dir sound (Ordnance.Award.cover sum) pos
    (health.nn.mpr (health.hor_silver hy)) (fun i => health.fit g.Q (bounds i))
    (health.nn.mpr (h.live g width priced hy ny backs).1) hg

lemma Trade.award_cheap (h : m.Trade A c n) (body : A.Body) (dv : d.Valid)
    (g : A.Award d) {U} (priced : m.Prices c n U g.X g.fee)
    (valid : g.Valid n)
    (star : g.Star p u) (hg : p.Homog j)
    {y : σ → ℝ} (hy : 0 ≤ y) (ny : y ≠ 0)
    {b : ℝ} (pos : 0 < b) (backs : S.Backs m.aperture (d.width y) b)
    (bounds : ∀ j i, |b * u j i| ≤ y i) :
    g.Cheap (Subunion.tag p j) b y :=
  h.cheap_of_star g (Ordnance.chamber_active body dv g.X) (fun _ => body.width g.X.cell)
    priced valid.eligible.sound valid.sum star hg hy ny pos backs bounds

lemma Trade.sponsor (h : m.Trade A c n) (body : A.Body) (dv : d.Valid) :
    m.Sponsor A d c n := by
  intro u p j hg g star U priced active sound sum
  have := dv.nonempty
  obtain ⟨b,pos,backs,bounds⟩ := (dv.small (y:=1) m.aperture u fun _ => zero_lt_one).exists
  exact ⟨active,(h.cheap_of_star g active (fun _ => body.width g.X.cell) priced sound sum
    (Ordnance.Award.star_iff.mpr star) hg zero_le_one one_ne_zero pos backs bounds).eligible
      zero_le_one,sum⟩

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
