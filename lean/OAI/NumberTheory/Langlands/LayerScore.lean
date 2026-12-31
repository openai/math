module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Mix
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Saturation
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Pair mixing by bounded means
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Mix
open Filter

variable {I : Type}

private theorem adjoin (m : Mix I) (u : I → ℝ) {K : ℝ} (bd : ∀ i, |u i| ≤ K) :
    ∃ n : Mix I, n.support = m.support ∧ n.mass = m.mass ∧
      (∀ f x, m.has f x → n.has f x) ∧ ∃ x, n.has u x := by
  have sep : ∃ y, (∀ f x, m.has f x → f ≤ᶠ[m.support] u → x ≤ y) ∧
      ∀ f x, m.has f x → u ≤ᶠ[m.support] f → y ≤ x := by
    let S := {x | ∃ f, m.has f x ∧ f ≤ᶠ[m.support] u}
    have ne : S.Nonempty :=
      ⟨_,_,m.const (-K), Eventually.of_forall fun i => (abs_le.mp (bd i)).1⟩
    have ub (f x) (h : m.has f x) (hf : u ≤ᶠ[m.support] f) : x ∈ upperBounds S := by
      rintro z ⟨g,hg,le⟩
      exact hg.le h (le.trans hf)
    have b : BddAbove S :=
      ⟨_,ub _ _ (m.const K) (Eventually.of_forall fun i => (abs_le.mp (bd i)).2)⟩
    exact ⟨sSup S,fun _ _ h le => le_csSup b ⟨_,h,le⟩,
      fun _ _ h le => csSup_le ne (fun _ hx => ub _ _ h le hx)⟩
  obtain ⟨y,yl,yh⟩ := sep
  have mono {f : I → ℝ} {x} (h : m.has f x) (c : ℝ)
      (le : f ≤ᶠ[m.support] (fun i => u i * c)) : x ≤ y * c := by
    rcases lt_trichotomy c 0 with lt|rfl|gt
    · rw [← le_div_iff_of_neg lt,div_eq_mul_inv]
      apply yh _ _ (h.mul _)
      exact le.mono fun i hi => by simpa only [div_eq_mul_inv] using ((le_div_iff_of_neg lt).mpr hi)
    · simpa using h.le (m.zero) (by simpa using le)
    · rw [← div_le_iff₀ gt,div_eq_mul_inv]
      apply yl _ _ (h.mul _)
      exact le.mono fun i hi => by simpa only [div_eq_mul_inv] using ((div_le_iff₀ gt).mpr hi)
  let H (f : I → ℝ) (x : ℝ) := ∃ c, m.has (fun i => f i - u i * c) (x - y * c)
  have keep f x (h : m.has f x) : H f x := ⟨0,by simpa⟩
  have hu : H u y := ⟨1,by simpa using m.zero⟩
  refine ⟨⟨m.support,m.mass,H,fun a => keep _ _ (m.const a),?_,?_,?_,?_⟩,rfl,rfl,keep,_,hu⟩
  · rintro f g x z ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    convert ha.add hb using 1
    · funext; ring
    · ring
  · rintro f x ⟨a,ha⟩ c
    refine ⟨a*c, ?_⟩
    convert ha.mul c using 1
    · funext; ring
    · ring
  · rintro f g x z ⟨a,ha⟩ ⟨b,hb⟩ le
    have k := mono (ha.sub hb) (b-a) (by
      filter_upwards [le] with i hi
      linarith)
    linarith
  · rintro f g x ⟨a,ha⟩ eq
    exact ⟨a,ha.congr (eq.sub (EventuallyEq.refl ..))⟩

def Ample (m : Mix I) := ∀ f : I → ℝ, (∃ K, ∀ i, |f i| ≤ K) → ∃ x, m.has f x

theorem ample_extension (m : Mix I) :
    ∃ n : Mix I, n.support = m.support ∧ n.mass = m.mass ∧
      (∀ f x, m.has f x → n.has f x) ∧ n.Ample := by
  let : Preorder (Mix I) := {
    le a b := ∀ f x, a.has f x → b.has f x
    le_refl a := fun _ _ h => h
    le_trans _ _ _ l r := fun _ _ h => r _ _ (l _ _ h)
  }
  let S := {n : Mix I | n.support = m.support ∧ n.mass = m.mass}
  have ub {C} (h : C ⊆ S) (ch : IsChain (· ≤ ·) C) (ne : C.Nonempty) :
      ∃ n ∈ S, ∀ a ∈ C, a ≤ n := by
    have lift {f g x y} (l : ∃ a ∈ C, Mix.has a f x) (r : ∃ a ∈ C, Mix.has a g y) :
        ∃ a ∈ C, Mix.has a f x ∧ Mix.has a g y := by
      obtain ⟨a,ac,ha⟩ := l
      obtain ⟨b,bc,hb⟩ := r
      rcases ch.total ac bc with le|le
      · exact ⟨b,bc,le _ _ ha,hb⟩
      · exact ⟨a,ac,ha,le _ _ hb⟩
    refine ⟨⟨m.support,m.mass,(fun f x => ∃ a ∈ C, Mix.has a f x), ?_,?_,?_,?_,?_⟩,
      ⟨rfl,rfl⟩, fun _ ha _ _ l => ⟨_,ha,l⟩⟩
    · obtain ⟨a,ha⟩ := ne
      exact fun x => ⟨a,ha,by rw [← (h ha).2]; exact a.const x⟩
    · intro _ _ _ _ l r
      obtain ⟨a,ha,ll,rr⟩ := lift l r
      exact ⟨a,ha,ll.add rr⟩
    · rintro _ _ ⟨a,ha,l⟩ c
      exact ⟨a,ha,l.mul c⟩
    · intro _ _ _ _ l r le
      obtain ⟨a,ha,ll,rr⟩ := lift l r
      exact ll.le rr (by rwa [(h ha).1])
    · rintro _ _ _ ⟨a,ha,l⟩ eq
      exact ⟨a,ha,l.congr (by rwa [(h ha).1])⟩
  obtain ⟨n,mn,hn,max⟩ := zorn_le_nonempty₀ S (fun _ a b y hy => ub a b ⟨y,hy⟩) m ⟨rfl,rfl⟩
  refine ⟨n,hn.1,hn.2,mn,?_⟩
  rintro f ⟨K,hK⟩
  obtain ⟨k,ks,km,le,y,hy⟩ := adjoin n f hK
  exact ⟨y,max ⟨ks.trans hn.1,km.trans hn.2⟩ le _ _ hy⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Mix

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair
open ArithmeticIntersections.Packet ArithmeticIntersections.Blend

variable {I : Type} {t : Terrain} {D : Desk t}

def hit (q : D.Pair) (x y : D.F.Single) : ℝ := rk (q.low x ⊓ q.high y)

lemma reverb (q : I → D.Pair) (m : Mix I) (mass : m.mass = 1) :
    ∃ r : D.Pair,
      (∀ x y f c, m.has f c → (∀ i, (q i).hit x y ≤ f i) → r.hit x y ≤ c) ∧
      (∀ x : D.roll.pred Mat.one, ∀ c, m.has (fun i => rk ((q i).bridge x)) c →
        rk (r.bridge x) = c) := by
  obtain ⟨n,_,e,g,h⟩ := m.ample_extension
  have k (c : ℝ) : n.has (fun _ => c) c := by simpa [e,mass] using n.const c
  let S := PP.pi (fun i => (q i).ambient.toPP)
  have b {a} (x : S.pred a) : ∃ c, n.has (fun i => rk (x i)) c := by
    refine h _ ⟨rk (⊤ : D.F.pred a), fun i => ?_⟩
    rw [abs_of_nonneg, ← (q i).low.rk_app, (q i).low.app_top]
    · exact rk_mono le_top
    · exact ((q i).ambient.len.bot).symm.trans_le (rk_mono (show ⊥ ≤ x i from bot_le))
  choose len hl using @b
  let L : S.Length ℝ := {
    val := fun x => len x
    bot := (hl _).eq' (k _) (fun i => (q i).ambient.len.bot)
    add f x := (hl x).eq' ((hl _).add (hl _)) (fun i => (q i).ambient.len.add f _)
  }
  have mono : L.Mono :=
    fun _ x y le => (hl x).le' (hl y) (fun _ => rk_mono (le _))
  let : RankQuotients.{0} := rankQuotients
  obtain ⟨T,⟨u⟩⟩ := (RankUL.Bdd.const UFrame.omega L).exists_ul (fun _ => mono)
  let diag := u.diag
  have diagLen {a} (x : S.pred a) : n.has (fun i => rk (x i)) (rk (diag x)) :=
    (show rk (diag x) = len x from u.len_diag x) ▸ hl x
  let mk (e : ∀ i, D.F.Emb (q i).ambient) : D.F.Emb T :=
    ⟨diag.comp (RawPP.Hom.pi (fun i => (e i).toHom)), fun x =>
      (diagLen (fun i => e i x)).eq' (k _) (fun i => (e i).rk_app _)⟩
  let low := mk (fun i => (q i).low)
  let high := mk (fun i => (q i).high)
  let br := diag.comp (RawPP.Hom.pi (fun i => (q i).bridge))
  have top : rk (⊤ : T.pred Mat.one) = 1 := by rw [← low.app_top,low.rk_app]; simp
  let A : Palette := ⟨⟨T, top⟩, u.complete⟩

  have lo {a} (x : D.F.pred a) : low x = diag (fun i => (q i).low x) := rfl
  have hi {a} (x : D.F.pred a) : high x = diag (fun i => (q i).high x) := rfl
  have be {a} (x : D.roll.pred a) : br x = diag (fun i => (q i).bridge x) := rfl
  let r : D.Pair := {
    ambient := A
    low := low
    high := high
    horizontal x := congrArg diag.app (funext fun i => (q i).horizontal x)
    bridge := br
    low_sf x := congrArg diag.app (funext fun i => (q i).low_sf x)
    high_sf x := congrArg diag.app (funext fun i => (q i).high_sf x)
    bound x c h := (diagLen (fun i => (q i).bridge x)).le' (k _) fun i => (q i).bound _ _ h
    central z _ x := by
      change T.pred _ at x
      obtain ⟨x,rfl⟩ := u.surj x
      change u.cls x ⊓ u.cls (fun _ i => (q i).bridge (D.sector z _)) ⊔
        u.cls x ⊓ u.cls (fun _ i => (q i).bridge (D.sector zᶜ _)) = _
      rw [← u.cls_inf, ← u.cls_inf, ← u.cls_sup]
      exact congrArg u.cls (funext fun _ => funext fun i => (q i).central z _)
    switch_low z _ _ _ h := by
      dsimp only
      rw [lo,be,hi,hi]
      simp_rw [← diag.app_inf, ← diag.app_sup]
      exact congrArg diag.app (funext fun i => (q i).switch_low z h)
    switch_high z _ _ _ h := by
      dsimp only
      rw [hi,be,lo,lo]
      simp_rw [← diag.app_inf, ← diag.app_sup]
      exact congrArg diag.app (funext fun i => (q i).switch_high z h)
  }
  refine ⟨r, ?_, fun x c hc => (diagLen (fun i => (q i).bridge x)).unique (g _ _ hc)⟩
  intro x y f c hc le
  change rk (low x ⊓ high y) ≤ c
  rw [lo,hi,← diag.app_inf]
  exact (diagLen _).le' (g _ _ hc) le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair

/-!
# Probing a strip profile: abstract finite layers
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {I : Type} {t : Terrain} {D E : Desk t}

/-- High unary query and level. -/
abbrev Note (D : Desk t) := D.F.Single × ℝ

/-- Low x overlap with horizontal layers. -/
abbrev Strip (D : Desk t) := D.F.Single → Note D → ℝ

structure Bears (s : Strip D) (q : D.Pair) : Prop where
  layer (x y) {n : ℕ} (hn : 0 < n) :
    q.hit x y ≤ (∑ j ∈ Finset.range n, s x (y, (j : ℝ) / n)) / n
  full (y) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range n, s ⊤ (y, (j : ℝ) / n)) / n ≤ rk y + 1 / n

lemma lower {s : Strip D} {q} (h : Bears s q) (y) {n : ℕ} (hn : 0 < n) :
    rk y ≤ (∑ j ∈ Finset.range n, s ⊤ (y, (j : ℝ) / n)) / n := by
  apply le_trans _ (h.layer _ y hn)
  rw [Desk.Pair.hit,q.low.app_top,top_inf_eq,q.high.rk_app]

/-- Strip bearing a pair with forcing at a horizon. -/
def Echo (s : Strip D) (l : Ultrafilter ℤ) (a b : ℝ) : Prop :=
  ∃ q, Bears s q ∧ q.Horizon l a b

open Blend

lemma resonate {s : I → Strip D} {q : I → D.Pair} {s' : Strip D}
    (h : ∀ i, Bears (s i) (q i)) (m : Mix I) (one : m.mass = 1)
    (avg : ∀ x a, m.has (fun i => s i x a) (s' x a)) :
    ∃ r, Bears s' r ∧
      ∀ x : D.roll.pred Mat.one, ∀ c, m.has (fun i => rk ((q i).bridge x)) c →
        rk (r.bridge x) = c := by
  have a (x y) (n : ℕ) :
      m.has (fun i => (∑ j ∈ Finset.range n, s i x (y, (j:ℝ)/n)) / n)
        ((∑ j ∈ Finset.range n, s' x (y, (j:ℝ)/n)) / n) := by
    simp_rw [div_eq_mul_inv]
    refine m.mul ?_ _
    generalize Finset.range n = u
    induction u using Finset.induction with
    | empty => simpa using m.zero
    | @insert k u nk ih =>
      simp only [Finset.sum_insert nk]
      exact m.add (avg _ _) ih
  obtain ⟨r,h1,h2⟩ := Desk.Pair.reverb q m one
  refine ⟨_,⟨fun x y _ hn => h1 _ _ _ _ (a ..) (fun i => (h i).layer x y hn),?_⟩,h2⟩
  intro y n hn
  simpa only [one,one_mul] using
    (a ⊤ y n).le' (m.const _) (fun i => (h i).full y hn)

lemma ultra {s : I → Strip D} {l : I → Ultrafilter ℤ} {a b : ℝ}
    (h : ∀ i, Echo (s i) (l i) a b)
    (u : Ultrafilter I) {s' : Strip D}
    (avg : ∀ x y, Tendsto (fun i => s i x y) u (𝓝 (s' x y))) :
    Echo s' (u.bind l) a b := by
  choose q g hz using h
  let m : Mix I := {
    support := u
    mass := 1
    has f c := Tendsto f u (𝓝 c)
    const c := by rw [one_mul]; exact tendsto_const_nhds
    add x y := x.add y
    mul x c := x.mul_const c
    le x y := le_of_tendsto_of_tendsto x y
    congr x e := x.congr' e
  }
  obtain ⟨r,c,k⟩ := resonate g m rfl avg
  refine ⟨r,c,fun x f hf => ?_⟩
  let v i := rk ((q i).bridge x)
  obtain ⟨z,_,lim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (u.map v) (by
      change ∀ᶠ i in (u : Filter I), v i ∈ Set.Icc (0:ℝ) 1
      refine Eventually.of_forall fun i => ⟨?_,?_⟩
      · exact (show rk (⊥ : (q i).ambient.Single) = 0 from
          (q i).ambient.len.bot).symm.trans_le (rk_mono bot_le)
      · rw [← (q i).ambient.rk_top_one]
        exact rk_mono le_top)
  change Tendsto v u (𝓝 z) at lim
  rw [k x z lim]
  intro S hS
  obtain ⟨V,vs,o,j⟩ := mem_nhds_iff.mp hS
  change ∀ᶠ i in (u : Filter I), ∀ᶠ n in (l i : Filter ℤ), _ ∈ S
  filter_upwards [(lim.const_mul (b-a)).eventually (o.mem_nhds j)] with i hi
  exact (hz i x f hf).eventually (mem_of_superset (o.mem_nhds hi) vs)

lemma score_bound [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : I → D.F.Single} {v c : ℝ} {s : Strip D} {q} (h : Bears s q)
    (le : ∀ a, (∑ i, w i * s (x i) a) - v * s ⊤ a ≤ c)
    (y) : q.score x w v y ≤ c := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n : ℕ => c + |v| * (1 / (n:ℝ))) atTop (𝓝 c) by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |v|).const_add c) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let a (j : ℕ) := (y,(j:ℝ)/n)
  let u := Finset.range n
  have vbd : v * ((∑ j ∈ u, s ⊤ (a j)) / n) ≤ v * rk y + |v| * (1 / n) := by
    rcases le_total 0 v with p|p
    · rw [abs_of_nonneg p, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h.full y hn) p
    · exact (mul_le_mul_of_nonpos_left (lower h y hn) p).trans
        (le_add_of_nonneg_right (by positivity))
  have sum := Finset.sum_le_sum (s := u) (fun j _ => sub_le_iff_le_add.mp (le (a j)))
  rw [Finset.sum_comm,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at sum
  unfold Desk.Pair.score
  rw [sub_le_iff_le_add]
  calc
    _ ≤ (∑ i, ∑ j ∈ u, w i * s (x i) (a j)) / n := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h.layer _ _ hn) (hw _)
    _ ≤ (↑u.card * c + v * (∑ j ∈ u, s ⊤ (a j))) / n :=
      div_le_div_of_nonneg_right sum np.le
    _ ≤ _ := by
      rw [add_div, show u.card = n from Finset.card_range _, mul_div_cancel_left₀ _ np.ne',
        mul_div_assoc]
      linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
