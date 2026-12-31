module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal

/-!
# Batch positivity

A presentation that contributes actual assembly lifts also contributes after
batching, on either slot. No gap losses.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M]
  {I : Type} [Finite I]

theorem biproAssembly {C : Ac.{0}} [Abel C] [Measured C] {Ω : M}
    {V X : I → C} (v : BiproData V) (x : BiproData X)
    {K : ∀ i, M → Sb (V i)} {μ : I → M → ℝ} {b : ∀ i, M → Mor (V i) (X i)}
    (hb : ∀ i, Assembly Ω (K i) (μ i) (b i))
    {β : M → Mor v.obj x.obj}
    (proj : ∀ ω i, β ω ≫ₐ x.proj i = v.proj i ≫ₐ b i ω) :
    Assembly Ω (fun ω => meet fun i => (v.proj i).pull (K i ω))
      (fun ω => ∑ᶠ i, μ i ω) β where
  add := by
    refine ⟨x.ext_in fun i => ?_, fun a b hab => x.ext_in fun i => ?_⟩
    · rw [proj, (hb i).add.bot, Mor.seq_zero, Mor.zero_seq]
    · rw [proj, (hb i).add.add hab, Mor.seq_add, Mor.add_seq, proj, proj]
  supp ω := x.ext_in fun i => by rw [proj, (hb i).supp, proj]
  kill ω := by
    rw [biproKer x]
    refine meet_mono fun i => ?_
    rw [proj, Mor.ker_seq]
    exact Mor.pull_mono _ ((hb i).kill ω)
  anti _ _ h := meet_mono fun i => Mor.pull_mono _ ((hb i).anti h)
  mass := by
    let := Fintype.ofFinite I
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_eq_zero fun i _ => (hb i).mass.bot
    · simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hb i).mass.add hab
  bound ω := by
    let := Fintype.ofFinite I
    rw [biproCodim, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun i _ => (hb i).bound ω
  attains := by
    rw [biproLen x]
    exact finsum_congr fun i => (hb i).attains
  generates s hs := by
    have eq (i) (ω) : b i ω ≫ₐ x.incl i = v.incl i ≫ₐ β ω := by
      refine x.ext_in fun j => ?_
      rw [Mor.seq_assoc, Mor.seq_assoc, proj, ← Mor.seq_assoc (v.incl i)]
      by_cases e : i = j
      · subst j
        rw [v.diag, x.diag, Mor.aid_seq, Mor.seq_aid]
      · rw [v.off e, x.off e, Mor.seq_zero, Mor.zero_seq]
    have ht (i) : (x.incl i).pull s = ⊤ := by
      refine (hb i).generates _ fun ω => ?_
      rw [← Mor.push_le_iff, ← Mor.range_seq, eq]
      exact le_trans (Mor.range_seq_le ..) (hs ω)
    have ht' : s.proj = 0 := x.ext_out fun i => by
      rw [Mor.seq_zero, ← Mor.range_le_ker_iff, Sb.ker_proj,
        ← Mor.push_top, Mor.push_le_iff, ht]
    rw [← s.ker_proj, ht', Mor.ker_zero]

theorem biproZero {C : Ac} (X : I → C) (h : ∀ i, IsZeroA (X i)) :
    IsZeroA (bipro X) := by
  change aid _ = 0
  refine bipro.ext_out fun i => ?_
  rw [Mor.seq_aid, Mor.seq_zero]
  exact (h i).eq_from _

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

theorem Atom.Pos.at_bipro {h : House S} {a : Atom h}
    (shift : LinearShift h.cat) {z : I → h.cat.ac} (hz : ∀ i, a.Pos (z i)) :
    a.Pos (bipro z) := by
  have hz' (j : ℤ)
      (H : ∀ i, IsZeroA (obs a.view (h.cat.unpack (z i)) j)) :
      IsZeroA (obs a.view (h.cat.unpack (bipro z)) j) := by
    obtain ⟨F, e⟩ := shift j
    apply IsZeroA.of_iso _ (a.view.iso (e (bipro z)).some.symm)
    apply IsZeroA.of_iso _ ((F.seq a.view).biproIso z)
    exact biproZero _ fun i => (H i).of_iso (a.view.iso (e (z i)).some)
  exact ⟨fun j p => hz' j fun i => (hz i).1 j p, fun j p => hz' j fun i => (hz i).2 j p⟩

theorem Atom.Pos.sum {h : House S} {a : I → Atom h} {z : h.cat.ac}
    (hz : ∀ i, (a i).Pos z) : (Atom.sum a).Pos z :=
  ⟨fun j p => biproZero _ fun i => (hz i).1 j p,
   fun j p => biproZero _ fun i => (hz i).2 j p⟩

namespace Deal

variable {x : Hall S} {y : Hall S} {d : Deal x y M} {Ω : M}

theorem Offered.batchL {j} {u : d.OfferAt j} (hu : d.Offered Ω u)
    (he : x.real.Exact) :
    d.batchL.Offered Ω u where
  pos := by
    intro b
    cases b with
    | unit i => exact hu.pos i
    | sum f => exact Atom.Pos.sum fun i => hu.pos (f i)
  assembly := by
    intro b
    cases b with
    | unit i => exact hu.assembly i
    | sum f =>
      let v := ((tRight (y.wire j)).seq x.real).mapBipro (biproData fun i => x.wire (f i))
      let t := biproData fun i => x.view (f i) u.tgt
      have eq : (fun ω => x.real.sub (d.batchL.ker (Batch.sum f) j ω)) =
          (fun ω => meet fun i => (v.proj i).pull (x.real.sub (d.ker (f i) j ω))) := by
        funext ω
        change x.real.sub (meet _) = _
        rw [sub_meet he]
        refine congrArg (meet ·) (funext fun i => ?_)
        exact he.sub_pull _ _
      change Assembly Ω (fun ω => x.real.sub (d.batchL.ker _ _ ω)) _ _
      rw [eq]
      refine biproAssembly v t (fun i => hu.assembly (f i)) ?_
      intro ω i
      unfold Atom.output
      change ((_ ≫ₐ bipro.map _) ≫ₐ bipro.proj _ _) = _
      erw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc]
      exact (congrArg (· ≫ₐ (x.atom (f i)).view.map (u.arrow ω))
        (Atom.weigh_proj (fun i => x.atom (f i)) (y.wire j) i)).trans (Mor.seq_assoc _ _ _)

theorem Lifts.batchL (h : d.Lifts) (he : x.real.Exact) : d.batchL.Lifts :=
  fun j ω => (h j ω).imp fun _ hu => hu.batchL he

theorem Lifts.batchR (h : d.Lifts) (he : x.real.Exact)
    (shift : LinearShift x.cat) : d.batchR.Lifts := by
  intro b Ω
  cases b with
  | unit j =>
    obtain ⟨u, hu⟩ := h j Ω
    exact ⟨u, hu.pos, hu.assembly⟩
  | sum g =>
    choose u hu using fun j => h (g j) Ω
    let W := fun j => y.wire (g j)
    let T := fun j => (u j).tgt
    let f (ω) : Mor (x.w (bipro W)) (bipro T) :=
      bipro.lift fun j => x.w.map (bipro.proj W j) ≫ₐ (u j).arrow ω
    refine ⟨⟨_, f⟩, fun i => Atom.Pos.at_bipro shift (fun j => (hu j).pos i), ?_⟩
    intro i
    let src := ((tLeft (x.wire i)).seq x.real).mapBipro (biproData W)
    let tgt := (x.view i).mapBipro (biproData T)
    have eq : (fun ω => x.real.sub (d.batchR.ker i (Batch.sum g) ω)) =
        (fun ω => meet fun j => (src.proj j).pull (x.real.sub (d.ker i (g j) ω))) := by
      funext ω
      change x.real.sub (meet _) = _
      rw [sub_meet he]
      refine congrArg (meet ·) (funext fun j => ?_)
      exact he.sub_pull _ _
    rw [eq]
    refine biproAssembly src tgt (fun j => (hu j).assembly i) ?_
    intro ω j
    unfold Atom.output
    change (((x.atom i).run (bipro W)).hom ≫ₐ (x.view i).map (f ω)) ≫ₐ
      (x.view i).map (bipro.proj T j) = _
    unfold f
    rw [Mor.seq_assoc, ← AF.map_seq, bipro.lift_proj, AF.map_seq, ← Mor.seq_assoc]
    exact (congrArg (· ≫ₐ (x.view i).map ((u j).arrow ω))
      ((x.atom i).compare.natural (bipro.proj W j)).symm).trans (Mor.seq_assoc _ _ _)


omit [GeneralizedBooleanAlgebra M] in
lemma ext {d d' : Deal x y M} (k : ∀ i j ω, d.ker i j ω = d'.ker i j ω)
    (m : ∀ i j ω, d.mass i j ω = d'.mass i j ω) : d = d' := by
  cases d; cases d'
  exact congr (congrArg _ (funext fun i => funext fun j => funext (k i j)))
    (funext fun i => funext fun j => funext (m i j))

omit [GeneralizedBooleanAlgebra M] in
@[simp] theorem swap_swap (d : Deal x y M) : d.swap.swap = d := by
  refine ext (fun i j ω => ?_) fun _ _ _ => rfl
  dsimp only [swap]
  rw [← Mor.seq_pull, tSymmetry, Mor.aid_pull]

theorem Valid.swap {bank : Bank S} (h : d.Valid bank) (hc : bank.Closed) :
    d.swap.Valid bank where
  bot i j := by dsimp only [Deal.swap]; rw [h.bot, Mor.pull_top]
  sup i j a b := by dsimp only [Deal.swap]; rw [h.sup, Mor.pull_inf]
  lifts := h.swap_lifts
  swap_lifts := (swap_swap d).symm ▸ h.lifts
  credit i j ω := hc.swap (h.credit _ _ ω)

theorem Good.swap {bank : Bank S} (h : d.Good bank) : d.swap.Good bank :=
  ⟨h.toValid.swap h.closed, h.right, h.left, h.right_complete, h.left_complete, h.closed⟩

omit [GeneralizedBooleanAlgebra M] in
theorem swap_batchL (d : Deal x y M) : d.batchL.swap = d.swap.batchR := by
  refine ext ?_ ?_
  · intro j b ω
    cases b with
    | unit => rfl
    | sum f =>
      change (tBraid (y.wire j) (bipro (fun i => x.wire (f i)))).hom.pull (meet _) =
        meet (fun i => _)
      rw [pull_meet]
      refine congrArg (meet ·) (funext fun i => ?_)
      change _ = (y.wire j ◁ₐ bipro.proj (fun i => x.wire (f i)) i).pull
        ((tBraid _ _).hom.pull _)
      rw [← Mor.seq_pull, ← Mor.seq_pull, tBraid_nat]
  · intro j b ω
    cases b <;> rfl

omit [GeneralizedBooleanAlgebra M] in
theorem swap_batchR (d : Deal x y M) : d.batchR.swap = d.swap.batchL := by
  simpa only [swap_swap] using (congrArg Deal.swap (swap_batchL d.swap)).symm

theorem Proper.batchL (h : d.Proper) : d.batchL.Proper where
  bot := by
    intro b j
    cases b with
    | unit => exact h.bot _ _
    | sum => simp only [Deal.batchL, h.bot, Mor.pull_top, meet_top]
  sup := by
    intro b j ω ω'
    cases b with
    | unit => exact h.sup _ _ _ _
    | sum => simp only [Deal.batchL, h.sup, Mor.pull_inf, meet_inf]

variable {bank : Bank S}

theorem Valid.batchL (h : d.Valid bank) (hc : bank.Closed)
    (ex : x.real.Exact) (ey : y.real.Exact) (sy : LinearShift y.cat) :
    d.batchL.Valid bank where
  toProper := h.toProper.batchL
  lifts := h.lifts.batchL ex
  swap_lifts := by rw [swap_batchL]; exact h.swap_lifts.batchR ey sy
  credit := by
    intro b j Ω
    cases b with
    | unit => exact h.credit _ _ _
    | sum =>
      change bank (meet _) 0
      refine meet_induction _ (fun U => bank U 0) (hc.top _ _) (fun _ _ => hc.inf) (fun i => ?_)
      exact hc.pull _ _ (h.credit _ _ _)

theorem Valid.batchR (h : d.Valid bank) (hc : bank.Closed)
    (ex : x.real.Exact) (ey : y.real.Exact) (sx : LinearShift x.cat) :
    d.batchR.Valid bank := by
  rw [← swap_swap d.batchR, swap_batchR]
  exact ((h.swap hc).batchL hc ey ex sx).swap hc

theorem Valid.batch (h : d.Valid bank) (hc : bank.Closed)
    (ex : x.real.Exact) (ey : y.real.Exact)
    (sx : LinearShift x.cat) (sy : LinearShift y.cat) :
    d.batch.Valid bank :=
  (h.batchR hc ex ey sx).batchL hc ex ey sy


omit [GeneralizedBooleanAlgebra M] in
theorem batch_comm (d : Deal x y M) : d.batchR.batchL = d.batchL.batchR := by
  refine ext ?_ ?_ <;> intro bx by' ω
  · cases bx with
    | unit => cases by' <;> rfl
    | sum f =>
      cases by' with
      | unit => rfl
      | sum g =>
        let X := fun i => x.wire (f i)
        let Y := fun j => y.wire (g j)
        change meet (fun i => (bipro.proj X i ▷ₐ bipro Y).pull
            (meet (fun j => (X i ◁ₐ bipro.proj Y j).pull (d.ker (f i) (g j) ω)))) =
          meet (fun j => (bipro X ◁ₐ bipro.proj Y j).pull
            (meet (fun i => (bipro.proj X i ▷ₐ Y j).pull (d.ker (f i) (g j) ω))))
        apply eq_of_forall_le_iff
        intro z
        simpa only [le_meet, pull_meet, ← Mor.seq_pull, wr_seq_wl, wl_seq_wr] using
          (forall_comm (p := fun i j =>
            z ≤ (bipro.proj X i ⊗ₐ bipro.proj Y j).pull (d.ker (f i) (g j) ω)))
  · cases bx <;> cases by' <;> try rfl
    rename_i I _ f J _ g
    let := Fintype.ofFinite I; let := Fintype.ofFinite J
    change ∑ᶠ i, ∑ᶠ j, d.mass (f i) (g j) ω = ∑ᶠ j, ∑ᶠ i, d.mass (f i) (g j) ω
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_comm

omit [GeneralizedBooleanAlgebra M] in
theorem swap_batch (d : Deal x y M) : d.batch.swap = d.swap.batch := by
  rw [Deal.batch, swap_batchL, swap_batchR, ← batch_comm]
  rfl

theorem Offered.batch (he : x.real.Exact) {j} {u : d.OfferAt j} (hu : d.Offered Ω u) :
    d.batch.Offered Ω (j := Batch.unit j) u :=
  (show d.batchR.Offered Ω (j := Batch.unit j) u from ⟨hu.pos, hu.assembly⟩).batchL he

theorem Offered.swap_batch (he : y.real.Exact) {i} {u : d.swap.OfferAt i}
    (hu : d.swap.Offered Ω u) :
    d.batch.swap.Offered Ω (j := Batch.unit i) u := by
  rw [Deal.swap_batch]
  exact hu.batch he

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
