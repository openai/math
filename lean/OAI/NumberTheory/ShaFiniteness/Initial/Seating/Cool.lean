module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Film
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Low.Curtain

/-!
# Seating through cooling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.HX.Obj
set_option synthInstance.maxSize 4096

open Cable

theorem Tune.Span.times_nat {G L : Scale} {t : Tune G L} {A : G.R} {x : L.R}
    (h : t.Span A x) (n : ℕ) :
    t.Span (A * n) (x * n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, mul_zero]; exact t.zero
  | succ _ ih => simpa only [Nat.cast_succ,mul_add,mul_one] using ih.add h

namespace Booth
variable {I : Type} {b : Booth} {a : b.W} (P : Palette b.Q.H I) (s : Set I) {p : b.P}

theorem cool_red {n : ℕ}
    (h : ∀ {c} (v : b.Q.C.Zone c), (P.pick s (b.Q.red p v)).dim * n = (b.Q.red p v).dim)
    (u : b.C.Zone a) :
    ((cool P).pick s (b.red p u)).dim * n = (b.red p u).dim := by
  obtain ⟨U,e⟩ := Screens.exists_rep u
  have r := b.red_screen p e
  apply ((screenCool P s r).dim.times_nat n).eq r.dim
  rw [Film.montage, Sub.dim_pi ((b.dye p U).painted P s).still,
    Film.montage, Sub.dim_pi (b.dye p U).still, mul_comm, ← Scale.sum_mul _ (by legal)]
  congr 1; funext j
  rw [Film.still_painted,P.part_dim,Sub.dim,mul_comm,← Film.frame,b.frame_dye]
  split
  · subst p
    rw [sub_mul,h,h]
  · simp

theorem lit_part {X : Band b.Q.H (core a)} {x : Band b.H a} (i : (b.ruby p).Lit X x) :
    i.gate.Matches (P.part s ⊤) ((cool P).part s ⊤) := by
  rw [i.test]
  let W := (P.part s (⊤ : X.obj.Sub))
  refine ⟨i.has W, ?_⟩
  have r : b.glint p W.zone = (b.glint p X.n).painted P s ⊔ b.glint p X.d := by
    apply Film.byFrame
    intro j
    rw [b.frame_glint (i.has W),Film.frame_sup,Film.frame_painted,b.frame_glint i.n.has,
      b.frame_glint i.d.has]
    split
    · subst p
      rw [sup_assoc,sup_eq_right.mpr i.d.has.1]; rfl
    · let d := (b.hot.room a j).den
      change d = P.pick s d ⊔ d ⊔ d
      rw [sup_eq_right.mpr (P.pick_le ..),sup_idem]
  change Screens (b.glint p W.zone) _
  rw [r]
  exact (screenCool P s i.n.screens).sup i.d.screens

variable {X : b.Q.H.Obj} (f : b.Facet p a X)

theorem facet_part : f.gate.Matches (P.part s ⊤) ((cool P).part s ⊤) := by
  rw [f.test, ← P.part_image]
  rw [show f.plate.image ⊤ = ⊤ from f.plate.range_eq]
  exact lit_part P s f.lit

theorem facet_proj : f.gate.Maps f.gate (P.proj s X) ((cool P).proj s f.obj) := by
  intro z
  symm
  rw [Palette.proj_eq, ← map_sub, ← facet_part P s f, ← facet_part P sᶜ f]
  constructor
  · have r : (P.proj s X).range = P.part s ⊤ := P.image_proj ..
    rw [← r, ← Tune.shot_range]
    exact Hom.mem_range.mpr ⟨z,rfl⟩
  · -- t.idx may not be small wrt obs; prove via image
    have r : Hom.id X - P.proj s X = P.proj sᶜ X := by
      rw [sub_eq_iff_eq_add, add_comm, ← P.proj_union (disjoint_compl_right),
        Set.union_compl_self, P.proj_univ]
    have r2 := congrArg b.tune.shot (sub_eq_iff_eq_add.mp r)
    rw [Tune.shot_id,Tune.shot_add] at r2
    have R := congrArg (fun g : _ ⟶ₕ _ => g z) r2
    simp only [Hom.id_apply,Hom.add_apply] at R
    have e : (P.proj sᶜ X).range = P.part sᶜ ⊤ := P.image_proj ..
    rw [← e, ← Tune.shot_range, sub_eq_iff_eq_add.mpr R]
    exact Hom.mem_range.mpr ⟨z,rfl⟩

end Booth

open Square

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem seated (h : z.Seated) : a.win.b.out.Seated := by
  intro p hp I _ _ e he
  obtain ⟨P,hP⟩ := h p hp I e he
  refine ⟨Booth.cool (b:=a.b) P, ⟨?_,?_⟩⟩
  · intro c u i
    exact Booth.cool_red (b:=a.b) P {i} (fun v => hP.red v i) u
  · intro s m hs hm i
    exact (Booth.facet_proj (b:=a.b) P {i} (a.gem s p m)).eq
      (a.performance.fly _ _ _ _ _) (hP.masks hs hm i)

end Ask
end OAI.NumberTheory.EllipticRank.Low
