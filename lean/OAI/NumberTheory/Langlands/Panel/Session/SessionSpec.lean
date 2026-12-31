module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.PanelBook
public import OAI.NumberTheory.Langlands.Panel.PanelSplit
import OAI.NumberTheory.Langlands.Panel.EvalProof
import OAI.NumberTheory.Langlands.SessionLimit
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Book.Book

/-! Macroscopic evaluation. -/

open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel.Session

variable [BookAPI] [SplitAPI] {τ : Type} {U : UFrame τ} {Ω : τ → Type}
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {S : Session U Ω}
variable {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι}

attribute [local instance] evalAPI_of_panel

private theorem rep (hL : S.Clean L) {x} (hx : S.Calm x) :
    S.cuts.lim.Rep (fun i => (S.P i).eval (L i) (x i)) (S.eval L x) := by
  obtain ⟨A,hx⟩ := hx
  apply Classical.epsilon_spec
  apply S.cuts.limit_of_thin (A := 1000*A)
  filter_upwards [hx,hL.fine zero_lt_one le_rfl] with i hi hL
  exact (S.P i).evalSpec.thin hL hi

private theorem rep_triv {z} (hz : S.Mild z) :
    S.cuts.lim.Rep (fun i => (S.P i).book (S.X i) (z i))
      (S.eval S.triv (fun i _ => z i)) := by
  have h : (fun i => (S.P i).eval (S.triv i) (fun _ => z i)) =
      (fun i => (S.P i).book (S.X i) (z i)) :=
    funext fun i => (S.P i).evalSpec.split_const (Split.single _ ()) _
  rw [← h]
  exact rep S.clean_triv hz.calm

private theorem rep_bk {z} (hz : S.Mild z) :
    S.cuts.lim.Rep (fun i => (S.P i).book (S.X i) (z i)) (S.book z) :=
  Classical.epsilon_spec ⟨_,rep_triv hz⟩

private theorem refines_eq (hL : S.Clean L)
    {κ : τ → Type} [∀ i, Finite (κ i)] {M : S.Layouts κ} (hM : S.Clean M)
    {f} (h : S.Refines L M f) {x} (hx : S.Calm x) :
    S.eval L (fun i => x i ∘ f i) = S.eval M x := by
  apply (rep hL (hx.comp f)).eq_close (rep hM hx)
  obtain ⟨A,hx⟩ := hx
  apply tendsto_le_eta tendsto_const_nhds (fun η => evalConst * η * A) (by fun_prop) (by ring)
  intro η hp he
  filter_upwards [hx,hL.fine hp he,hM.fine hp he,h (η^4) (by positivity)] with i hx hl hm hr
  rw [zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
  exact (S.P i).evalSpec.refines hl hm hr hx

private theorem spec_impl : S.Spec := by
  constructor
  · intros; apply rep <;> assumption
  · intros; apply rep_bk; assumption
  · intro ι _ L hL x _ t
    apply Eq.symm
    apply S.cuts.lim.eq_iff.mpr
    simp only [Pi.one_apply, one_mul]
    have ht : Tendsto (fun i => 17 * (L i).defect (len _)) U.f (𝓝 0) := by
      unfold Clean at hL
      simpa using hL.const_mul 17
    apply squeeze_zero (fun _ => rdist_nonneg ..) _ ht
    exact fun i => ((S.P i).models_eval (L i) (x i)).1 t
  · intros; apply refines_eq <;> assumption
  · intro ι _ L hL z hz
    exact (refines_eq hL S.clean_triv hL.refines_triv hz.calm).trans
      ((rep_triv hz).unique (rep_bk hz))
  · intro ι _ L hL x hx t ht
    symm
    apply (rep hL (hx.scale ht)).unique
    have h : (fun i => dilate t ((S.P i).eval (L i) (x i))) =
        (fun i => (S.P i).eval (L i) (fun j => (x i j).scale t)) :=
      funext fun i => (S.P i).evalSpec.dilate_eq _ fun _ => (Book.map_scale _ _ ht).symm
    rw [← h]
    exact (rep hL hx).cut_dilate t
  · intro ι _ L hL x y hx hy
    have h := (rep hL hx).cut_pair (rep hL hy)
    obtain ⟨A,hx⟩ := hx
    obtain ⟨B,hy⟩ := hy
    apply tendsto_le_eta h (fun η => evalConst * η * A * B) (by fun_prop) (by ring)
    intro η hp he
    filter_upwards [hx,hy,hL.fine hp he] with i hx hy hl
    exact (S.P i).evalSpec.pair_error hl hx hy
  · intro ι _ L hL x y z hx hy hz
    have h := ((rep hL hx).cut_add (rep hL hy)).cut_dist (rep hL hz)
    obtain ⟨A,hx⟩ := hx
    obtain ⟨B,hy⟩ := hy
    obtain ⟨C,hz⟩ := hz
    refine (show ∀ (u : τ → ℝ) (r : ℝ), (∀ i, 0 ≤ u i) →
      Tendsto (fun i => √(u i)) U.f (𝓝 r) → Tendsto u U.f (𝓝 (r^2)) from
      fun u r h t => (t.pow 2).congr fun i => Real.sq_sqrt (h i))
      _ _ (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    let D := max (max A B) C
    apply tendsto_le_eta h (fun η => evalConst * η * D) (by fun_prop) (by ring)
    intro η hp he
    filter_upwards [hx,hy,hz,hL.fine hp he] with i hx hy hz hl
    exact (S.P i).evalSpec.add_error hl (hx.mono (le_max_of_le_left (le_max_left ..)))
      (hy.mono (le_max_of_le_left (le_max_right ..))) (hz.mono (le_max_right ..))

public theorem api_of_panel : API where
  spec _ := spec_impl

end OAI.NumberTheory.Langlands.Panel.Session
