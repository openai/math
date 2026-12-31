module

public import OAI.NumberTheory.Langlands.AR.Sat
import OAI.NumberTheory.Langlands.AR.Proto

/-!
# Saturation by integral arrows: proof

The angle equality for a graph and the vertical summand ensures the graph specializes
to graphs on windows. Pair closure plus specialization on these graphs forces
additivity and composition.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open bip

namespace AF

variable {C D E : Ac} [Abel D] [Abel E] {X Y : C}
  (F : AF C D) (H : AF D E) (G : AF C E)

theorem range_le_graphSb {Z : D} (j : Mor Z (F (bip X Y))) (f : Mor (F X) (F Y)) :
    j.range ≤ F.graphSb f ↔ j ≫ₐ F.map fst ≫ₐ f = j ≫ₐ F.map snd := by
  constructor
  · intro h
    exact Mor.ext fun z => by simpa using h (show j z ∈ j.range from ⟨z, rfl⟩)
  · rintro h _ ⟨z, rfl⟩
    simpa using Mor.congr h z

/-- A square in a diagram can be read off from naturality on graphs. -/
theorem eq_of_push_sub_graph (e : ∀ A, Mor (H (F A)) (G A))
    (he : ∀ {A B} (k : Mor A B), H.map (F.map k) ≫ₐ e B = e A ≫ₐ G.map k)
    (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y))
    (h : (e (bip X Y)).push (H.sub (F.graphSb f)) ≤ G.graphSb g) :
    e X ≫ₐ g = H.map f ≫ₐ e Y := by
  let j := lift (aid _) f ≫ₐ (F.bipIso X Y).inv
  have hj₁ : j ≫ₐ F.map fst = aid _ := by simp [j]
  have hj₂ : j ≫ₐ F.map snd = f := by simp [j]
  have hj : j.range ≤ F.graphSb f := by
    rw [F.range_le_graphSb, ← Mor.seq_assoc, hj₁, hj₂, Mor.aid_seq]
  have hk : (H.map j ≫ₐ e (bip X Y)).range ≤ G.graphSb g := by
    rw [Mor.range_seq]
    exact ((e _).push_mono (H.map_range_le_sub hj)).trans h
  have aux {A} (k : Mor (bip X Y) A) :
      (H.map j ≫ₐ e _) ≫ₐ G.map k = H.map (j ≫ₐ F.map k) ≫ₐ e A := by
    rw [Mor.seq_assoc, ← he, ← Mor.seq_assoc, ← H.map_seq]
  rw [G.range_le_graphSb, ← Mor.seq_assoc, aux, aux, hj₁, hj₂, H.map_aid, Mor.aid_seq] at hk
  exact hk

variable {Z W : C}

/-- Post-compose a graph with two coordinates in the indexing category. -/
theorem graph_post (f : Mor (F X) (F Y)) (g : Mor (F Z) (F W))
    (a : Mor Y Z) (b : Mor Y W) :
    (F.map ((snd : Mor (bip X Y) Y) ≫ₐ lift a b)).push (F.graphSb f) ≤ F.graphSb g ↔
      (f ≫ₐ F.map a) ≫ₐ g = f ≫ₐ F.map b := by
  rw [Mor.push_le_iff]
  constructor
  · intro h
    refine Mor.ext fun x => ?_
    simpa [F.map_lift_apply] using
      h (show F.pair x (f x) ∈ F.graphSb f from F.pair_mem_graphSb.mpr rfl)
  · intro h p hp
    simpa [F.map_lift_apply, F.mem_graphSb.mp hp] using Mor.congr h (F.map fst p)

/-- Just change the output of a graph. -/
theorem graph_out (f : Mor (F X) (F Y)) (g : Mor (F X) (F Z)) (a : Mor Y Z) :
    (F.map (lift fst (snd ≫ₐ a))).push (F.graphSb f) ≤ F.graphSb g ↔
      g = f ≫ₐ F.map a := by
  rw [Mor.push_le_iff]
  constructor
  · intro h
    refine Mor.ext fun x => ?_
    simpa [F.map_lift_apply] using
      h (show F.pair x (f x) ∈ F.graphSb f from F.pair_mem_graphSb.mpr rfl)
  · intro h p hp
    simp [F.map_lift_apply, h, F.mem_graphSb.mp hp]

end AF

namespace AR

variable {I : Type} {n : I → ℝ} {R : AR n} {X Y Z W : R.C}
  {f : Mor (R.gen X) (R.gen Y)} {m : ∀ v, Mor (R.win v X) (R.win v Y)}

theorem Integral.exists_at (hf : R.Integral f) (v : I) (a b : ℝ) :
    ∃ g : Mor (R.win v X a b) (R.win v Y a b),
      (R.winAt v a b).graphSb g = R.sp v (R.gen.graphSb f) a b := by
  have h : R.defect v (R.gen.graphSb f) (R.gen.prodSb ⊥ ⊤) a b = 0 := by
    apply R.defect_zero_of_eq v (ne_bot_of_le_ne_bot (R.d_top_ne_bot X) hf)
    · rw [d_prodSb, d_bot, zero_add]
      exact R.d_top_ne_bot _
    · rw [AF.graphSb_sup, AF.graphSb_inf, d_bot, add_zero,
        ← R.gen.prodSb_top X Y, d_prodSb, d_prodSb, d_bot, zero_add]
      exact add_le_add hf le_rfl
  have hi := (R.defect_eq_zero ..).mp h
  have hs := (R.defect_eq_zero' ..).mp h
  rw [AF.graphSb_inf, sp_bot, sp_prodSb, sp_bot, sp_top] at hi
  rw [AF.graphSb_sup, sp_top, sp_prodSb, sp_bot, sp_top] at hs
  exact (R.winAt v a b).of_complement _ hi.symm hs.symm

theorem Integral.exists_ready (hf : R.Integral f) : ∃ m, R.Ready f m := by
  choose g hg using hf.exists_at
  have he (v : I) {a b c d} (h : a ≤ c) (k : b ≤ d) :
      (R.win v X).ch a b c d ≫ₐ g v c d = g v a b ≫ₐ (R.win v Y).ch a b c d := by
    apply (R.winAt v a b).eq_of_push_sub_graph (.id _) (R.winAt v c d)
      (fun A => (R.win v A).ch a b c d)
      (fun i => (((R.win v).map i).seg_nat h k).symm)
    rw [AF.id_sub, hg, hg]
    exact (R.sp_strict v _).isSub h k
  exact ⟨fun v => Win.mkMor (g v) (he v), hf, fun v a b => (hg v a b).symm⟩

namespace Ready

theorem post {g : Mor (R.gen Z) (R.gen W)} {l} (h : R.Ready f m) (k : R.Ready g l)
    (a : Mor Y Z) (b : Mor Y W)
    (he : (f ≫ₐ R.gen.map a) ≫ₐ g = f ≫ₐ R.gen.map b) (v : I) :
    (m v ≫ₐ (R.win v).map a) ≫ₐ l v = m v ≫ₐ (R.win v).map b := by
  rw [← AF.graph_post] at he
  refine Mor.seg_ext fun s t => ?_
  have hs := R.sp_naturalAt v _ he s t
  rw [h.sp_graph, k.sp_graph, AF.graph_post] at hs
  exact hs

theorem out {g : Mor (R.gen X) (R.gen Z)} {l} (h : R.Ready f m) (k : R.Ready g l)
    (a : Mor Y Z) (he : g = f ≫ₐ R.gen.map a) (v : I) :
    l v = m v ≫ₐ (R.win v).map a := by
  rw [← AF.graph_out] at he
  refine Mor.seg_ext fun s t => ?_
  have hs := R.sp_naturalAt v _ he s t
  rw [h.sp_graph, k.sp_graph, AF.graph_out] at hs
  exact hs

theorem of_component (hi : R.Integral f)
    (k : ∀ l, R.Ready f l → ∀ v, l v = m v) : R.Ready f m := by
  obtain ⟨l, hl⟩ := hi.exists_ready
  rwa [← funext (k l hl)]

theorem neg (h : R.Ready f m) : R.Ready (-f) (-m) :=
  of_component h.integral.neg fun l k v => by
    simpa using h.out k (-aid Y) (by simp) v

theorem add {g : Mor (R.gen X) (R.gen Y)} {l} (h : R.Ready f m) (k : R.Ready g l) :
    R.Ready (f+g) (m+l) :=
  of_component (h.integral.add k.integral) fun r hr v => by
    obtain ⟨p, ip, hf, hg⟩ := h.integral.pair k.integral
    obtain ⟨m', hp⟩ := ip.exists_ready
    rw [Pi.add_apply, hp.out h _ hf.symm v, hp.out k _ hg.symm v, ← Mor.seq_add,
      ← AF.map_add]
    exact hp.out hr _ (by rw [AF.map_add, Mor.seq_add, hf, hg]) v

theorem seq {g : Mor (R.gen Y) (R.gen Z)} {l} (h : R.Ready f m) (k : R.Ready g l) :
    R.Ready (f ≫ₐ g) (fun v => m v ≫ₐ l v) :=
  of_component (h.integral.seq k.integral) fun r hr v => by
    obtain ⟨p, ip, hf, hg⟩ := h.integral.pair hr.integral
    obtain ⟨m', hp⟩ := ip.exists_ready
    rw [hp.out hr _ hg.symm v, hp.out h _ hf.symm v]
    exact (hp.post k fst snd (by rw [hf, hg]) v).symm

private theorem rk_graph_over {C D : Ac} [Abel D] [Measured D]
    (F : AF C D) {A B : C} (g : Mor (F A) (F B)) (U : Sb (F A)) :
    rk (F.graphOver g U) = rk U :=
  F.len_graphOver _ _ _

theorem graph_over (h : R.Ready f m) (U : Sb (R.gen X)) (v : I) (a b : ℝ) :
    R.sp v (R.gen.graphOver f U) a b =
      (R.winAt v a b).graphOver ((m v).seg a b) (R.sp v U a b) := by
  apply eq_of_le_of_rk_ge
  · rw [AF.graphOver, AF.graphOver, ← h.sp_graph]
    exact (R.sp_inf_le ..).trans (inf_le_inf (R.sp_pull_le ..) le_rfl)
  · rw [rk_graph_over, R.rk_sp, R.rk_sp, rk_graph_over]

theorem sp (h : R.Ready f m) {U : Sb (R.gen X)} {V : Sb (R.gen Y)} (he : f.push U ≤ V)
    (v : I) (a b : ℝ) :
    ((m v).seg a b).push (R.sp v U a b) ≤ R.sp v V a b := by
  rw [← AF.snd_push_graphOver] at he
  have he' := R.sp_naturalAt v _ he a b
  rwa [h.graph_over, AF.snd_push_graphOver] at he'

theorem natural (h : R.Ready f m) (S : R.Stationary) (v : I) (t : ℝ) :
    (Win.map (S.shift v t)).map (m v) ≫ₐ ((S.iso v t).app Y).hom =
      ((S.iso v t).app X).hom ≫ₐ (Win.shift _ t).map (m v) := by
  refine Mor.seg_ext fun a b => Eq.symm ?_
  apply (R.winAt v a b).eq_of_push_sub_graph (S.shift v t) (R.winAt v (a+t) (b+t))
    (fun A => ((S.iso v t).app A).hom.seg a b)
    (fun i => congrArg (fun j => Mor.seg j a b) ((S.iso v t).natural i))
    ((m v).seg a b) ((m v).seg (a+t) (b+t))
  rw [← h.sp_graph, ← h.sp_graph, ← S.move_eq, S.move_sp]

end Ready

/-- Closure of ready arrows (saturation theorem). -/
theorem satAPI : SatAPI where
  ok _ := {
    exists_ready := Integral.exists_ready
    add := Ready.add
    neg := Ready.neg
    seq := Ready.seq
    sp := fun h k => h.sp k
    d_iso := Integral.d_iso
    natural := fun S _ _ _ _ h => h.natural S
  }

end AR
end OAI.NumberTheory.Langlands
