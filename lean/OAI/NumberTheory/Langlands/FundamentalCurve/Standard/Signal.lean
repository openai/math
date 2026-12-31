module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Monitor.Signal

/-!
# Identifying the single-stage signals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Shape Monitor

variable {k : Type} [Field k] {D E : Display k}

private def Tiny (S : Deck D Time) (U : D.Patch) : Prop :=
  U ≠ ⊤ ∧ Stands S U ∧ ∀ V, V ≠ ⊤ → Stands S V → U ≤ V → V ≤ U

private theorem Tiny.separate {S : Deck D Time} {U V : D.Patch}
    (h : Tiny S U) (k : Stands S V) (d : ¬ V ≤ U) : U ⊔ V = ⊤ := by
  by_contra n
  have st : Stands S (U ⊔ V) := fun t => by
    rw [Display.Patch.restrict_sup, h.2.1, k]
  exact d (le_sup_right.trans (h.2.2 _ n st le_sup_left))

/-- Test period n log q. -/
def flash (q : Nat.Primes) : Time := Multiplicative.ofAdd (Real.log q.val)

/-- Only flashes of the correct color can occur among periods of closed points. -/
def Monochrome (S : Deck D Time) (p : Nat.Primes) (U : D.Patch) : Prop :=
  ∀ V, U ≤ V → IsCoatom V → ∀ q, ∀ n : ℕ, 0 < n →
    V.restrict (S.move (flash q ^ n)) = V → q = p

def FilterGlass (S : Deck D Time) (p : Nat.Primes) : Set D.Patch :=
  {U | Stands S U ∧ Thin U ∧ Monochrome S p U}

private theorem monotone_color {S : Deck D Time} {p q} {U V}
    (m : Monochrome S p U) (h : Signal S q V) (l : U ≤ V) : q = p := by
  obtain ⟨-,W,r,c,h⟩ := h
  apply m _ (l.trans r) c q 1 one_pos
  rw [pow_one,h]
  exact AddSubgroup.mem_zmultiples _

private theorem flash_color {p q : Nat.Primes} {n : ℕ} (hn : 0 < n)
    (h : (flash q ^ n).toAdd ∈ AddSubgroup.zmultiples (Real.log p.val)) : q = p := by
  have one (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (one p)
  obtain ⟨m,h⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  change m • _ = n • Real.log q.val at h
  rw [zsmul_eq_mul,nsmul_eq_mul] at h
  have ma : (0 : ℝ) < m := pos_of_mul_pos_left
    (h.symm ▸ mul_pos (by positivity) (Real.log_pos (one q))) (Real.log_pos (one p)).le
  lift m to ℕ using (show 0 < m by exact_mod_cast ma).le
  rw [Int.cast_natCast, ← Real.log_pow, ← Real.log_pow] at h
  have e : p.val ^ m = q.val ^ n := by
    exact_mod_cast Real.log_injOn_pos (pow_pos (pos p) _) (pow_pos (pos q) _) h
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp
    (q.property.dvd_of_dvd_pow (e ▸ dvd_pow_self _ hn.ne')))
private theorem focus [IsPrest E] {S : Deck D Time} {T : Deck E Time}
    {F : DisplayMap D E} {O} (w : Pane F O)
    (turn : ∀ (V : E.Patch) t,
      (V.restrict F).restrict (S.move t) = (V.restrict (T.move t)).restrict F)
    {U : E.Patch} {p} (sep : U ⊔ O = ⊤)
    (m : Monochrome T p U) (g : Signal T p U) :
    Monochrome S p (U.restrict F) ∧ Signal S p (U.restrict F) := by
  have a := g.1
  have k {V} (l : U ≤ V) : V ⊔ O = ⊤ :=
    top_unique (sep.ge.trans (sup_le_sup_right l O))
  have proper {V} (l : U ≤ V) : V.restrict F ≠ ⊤ ↔ V ≠ ⊤ :=
    not_congr ⟨fun e => top_unique (w.reflects_le (k l) e.ge), by rintro rfl; rfl⟩
  have stab {V} (l : U ≤ V) (t) :
      (V.restrict F).restrict (S.move t) = V.restrict F ↔ V.restrict (T.move t) = V := by
    have r : U ≤ V.restrict (T.move t) :=
      (a.2.1 t).ge.trans (Display.Patch.restrict_mono l _)
    rw [turn]
    exact ⟨fun e => (w.reflects_le (k l) e.le).antisymm (w.reflects_le (k r) e.ge),
      fun e => by rw [e]⟩
  have t : Tiny S (U.restrict F) := by
    refine ⟨(proper le_rfl).mpr a.1, fun t => (stab le_rfl t).mpr (a.2.1 t), ?_⟩
    intro V n h l
    obtain ⟨_,r,rfl⟩ := w.lift_above l
    exact Display.Patch.restrict_mono
      (a.2.2 _ ((proper r).mp n) (fun t => (stab r t).mp (h t)) r) _
  have co {V} (l : U ≤ V) : IsCoatom (V.restrict F) ↔ IsCoatom V := by
    constructor
    · rintro ⟨n,h⟩
      refine ⟨(proper l).mp n, fun W hw => ?_⟩
      have h' : V.restrict F < W.restrict F :=
        lt_of_le_not_ge (Display.Patch.restrict_mono hw.le _)
          (fun e => hw.not_ge (w.reflects_le (k l) e))
      exact top_unique (w.reflects_le (k (l.trans hw.le)) (h _ h').ge)
    · rintro ⟨n,h⟩
      refine ⟨(proper l).mpr n, fun W hw => ?_⟩
      obtain ⟨_,r,rfl⟩ := w.lift_above hw.le
      rw [h _ (lt_of_le_of_ne r fun e => hw.ne (by rw [e]))]
      rfl
  constructor
  · intro V r c q n hn h
    obtain ⟨_,l,rfl⟩ := w.lift_above r
    exact m _ l ((co l).mp c) q n hn ((stab l _).mp h)
  · obtain ⟨-,_,l,c,h⟩ := g
    exact ⟨t,_,Display.Patch.restrict_mono l _,(co l).mpr c,
      fun t => (stab l t).trans (h t)⟩

private theorem intersection {U : Nat.Primes → E.Patch} (h : ∀ p, CutPatch (U p))
    {s} (f : Set.Finite s) :
    ∃ O : E.Patch, CutPatch O ∧ ∀ X t, t ∈ O.on X ↔ ∀ p ∈ s, t ∈ (U p).on X := by
  induction s, f using Set.Finite.induction_on with
  | empty =>
    exact ⟨⊤, fun _ => ⟨1, by simp⟩, fun _ _ => ⟨by simp, fun _ => trivial⟩⟩
  | @insert p s _ _ ih =>
    obtain ⟨O,c,m⟩ := ih
    refine ⟨U p ⊓ O, fun X => ?_, fun X t => ?_⟩
    · obtain ⟨a,e⟩ := h p X
      obtain ⟨b,g⟩ := c X
      exact ⟨a*b,by rw [Display.Patch.inf_on, e,g,PrimeSpectrum.basicOpen_mul]⟩
    · rw [Set.forall_mem_insert, ← m]
      rfl
variable {P : Pseudo k Timed}

namespace Lamps

theorem marks (l : Lamps P) : Indexed P (beacon P) ∧ Escapes (beacon P) := by
  obtain ⟨U,h,g⟩ := l.1
  have : U = beacon P := by
    funext p
    obtain ⟨-,m,c,d,-⟩ := h
    obtain ⟨_,a,b⟩ := c p
    exact (Beacon.eq_iff l.deletion ..).mp
      ⟨(m _).mpr ⟨p,rfl⟩,_,a,b,d p _ a b⟩
  exact this ▸ And.intro h g

theorem illuminated [∀ i, IsPrest (P.obj i)] (l : Lamps P) (I)
    {S : Deck (P.obj ⟨right I⟩) Time}
    (turn : ∀ (V : (P.obj whole).Patch) t,
      (V.restrict (P.map (forgetPrimes I))).restrict (S.move t) =
        (V.restrict (P.map (timeArrow whole t))).restrict (P.map (forgetPrimes I)))
    (p) :
    let F := P.map (forgetPrimes I)
    let M := (beacon P p).restrict F
    IsLeast (FilterGlass S p) M ∧
    (M ≠ ⊤ ↔ p ∈ I.val) ∧ ∀ V, Signal S p V ∧ Thin V ↔ p ∈ I.val ∧ V = M := by
  intro F
  let T := P.deck (flow.time whole)
  let U := beacon P
  let M q := (U q).restrict F
  obtain ⟨⟨inj,-,-,per,onto⟩,cut,esc⟩ := l.marks
  have sig q : Signal T q (U q) := l.deletion.beacon q
  have tiny q : Tiny T (U q) := (sig q).1
  obtain ⟨O,c,mem⟩ := intersection cut I.property
  have w : Pane F O := by
    have prop : (fun X => O.on X = ⊤) =
        fun X => ∀ q ∉ I.val, (beacon P q).on X = ⊤ := by
      ext X
      exact ⟨fun e q h => top_unique (fun _ t => (mem _ _).mp (e.ge t) q h),
        fun g => top_unique (fun _ t => (mem _ _).mpr (fun q h => (g q h).ge t))⟩
    exact ⟨by rw [prop]; exact onto I, c⟩
  have sep q (h : q ∈ I.val) : U q ⊔ O = ⊤ := by
    refine top_unique (fun X t z => ?_)
    by_cases a : t ∈ (U q).on X
    · exact .inl a
    refine .inr ((mem X t).mpr (fun b k => ?_))
    have d (r : U b ≤ U q) : False := by
      obtain ⟨n,v,m⟩ := tiny q
      exact k ((inj ((tiny b).2.2 _ n v r |>.antisymm r)) ▸ h)
    exact (show t ∈ (U q ⊔ U b).on X by
      rw [(tiny q).separate (tiny b).2.1 d]; exact z).resolve_left a
  have color q : Monochrome T q (U q) :=
    fun V r c z n hn h => flash_color hn ((per q _ r c _).mp h)
  have beam q (h : q ∈ I.val) : Monochrome S q (M q) ∧ Signal S q (M q) :=
    focus w turn (sep q h) (color q) (sig q)
  have n : M p ≠ ⊤ ↔ p ∈ I.val :=
    ⟨fun n => by
      by_contra a
      exact n (Display.Patch.ext fun Y => (onto I).mem Y p a),fun h => (beam p h).2.1.1⟩

  -- Thin invariant patches avoiding every other retained color.
  have least V (s : Stands S V) (t : Thin V)
      (avoid : ∀ q ∈ I.val, V ≤ M q → q = p) : M p ≤ V := by
    let J : Cof := ⟨I.val \ {p}, by
      simpa [Set.sdiff_eq, Set.compl_inter] using I.property.union (Set.finite_singleton p)⟩
    obtain ⟨W,-,rfl⟩ := w.extend V
    have meet q (k : q ∈ J.val) : U q ⊔ W = ⊤ := by
      refine top_unique (w.reflects_le ?_ ?_)
      · exact top_unique ((sep q k.1).ge.trans (sup_le_sup_right le_sup_left _))
      · exact (Tiny.separate (beam q k.1).2.1 s (mt (avoid q k.1) k.2)).ge
    intro Y y hy
    apply esc J W meet (fun X r e => w.single (l.2 I _ t) X r
      ((mem X r).mpr fun q h => e q fun k => h k.1))
    intro q h
    by_cases k : q = p
    · subst q
      exact hy
    exact ((onto I).mem Y q (fun m => h ⟨m,k⟩)).ge trivial

  have th : Thin (M p) := CutPatch.thin (fun Y => cut p (F.obj Y))
  have st : Stands S (M p) := fun t =>
    (turn _ _).trans (congrArg (·.restrict F) ((tiny p).2.1 t))
  refine ⟨⟨⟨st,th,?_⟩, fun _ h => least _ h.1 h.2.1 fun q k =>
    monotone_color h.2.2 (beam q k).2⟩, n, fun V => ⟨?_,?_⟩⟩
  · intro V r c
    exact (beam p (n.mp fun e => c.1 (top_unique (e.ge.trans r)))).1 V r c
  · rintro ⟨h,t⟩
    obtain ⟨z,s,m⟩ := h.1
    have le : M p ≤ V := least V s t fun q k b =>
      let d := beam q k
      (monotone_color d.1 h (m _ d.2.1.1 d.2.1.2.1 b)).symm
    have k := n.mp fun e => z (top_unique (e.ge.trans le))
    exact ⟨k, ((beam p k).2.1.2.2 V z s le).antisymm le⟩
  · rintro ⟨k,rfl⟩
    exact ⟨(beam p k).2, th⟩

theorem seen [∀ i, IsPrest (P.obj i)] (l : Lamps P) (I)
    {S : Deck (P.obj ⟨right I⟩) Time}
    (turn : ∀ (V : (P.obj whole).Patch) t,
      (V.restrict (P.map (forgetPrimes I))).restrict (S.move t) =
        (V.restrict (P.map (timeArrow whole t))).restrict (P.map (forgetPrimes I)))
    (p) :
    let F := P.map (forgetPrimes I)
    let M := (beacon P p).restrict F
    (M ≠ ⊤ ↔ p ∈ I.val) ∧ ∀ V, Signal S p V ∧ Thin V ↔ p ∈ I.val ∧ V = M := by
  exact (l.illuminated I turn p).2

end Lamps
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
